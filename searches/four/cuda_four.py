"""
CUDA wrapper for the four-black-square search (four_gpu.cu).
Uses the Windows CUDA driver (nvcuda.dll), NVRTC (nvrtc64_120_0.dll), and NumPy.
"""
import ctypes
import os
import site
import time
import numpy as np

DT_TRIPLE = np.dtype([('xy', 'i1', 6), ('tl', '<u2')])
DT_PEND = np.dtype([('xy', 'i1', 8), ('reason', 'u1'), ('pad', 'u1'), ('t0', '<u2'), ('steps', '<i4')])
DT_BATCH_ITEM = np.dtype([('k', 'i1'), ('pad', 'i1'), ('xy', 'i1', 30)])
DT_BATCH_RES = np.dtype([('status', '<i4'), ('t_start', '<i4'), ('t_guaranteed', '<i4'), ('dx_dy', '<i4')])

assert DT_TRIPLE.itemsize == 8
assert DT_PEND.itemsize == 16
assert DT_BATCH_ITEM.itemsize == 32
assert DT_BATCH_RES.itemsize == 16

S = 96
NB = 95 * S
BOARD_STRIDE = NB
VIS_WORDS = 528
UNDO_STRIDE = 4096
GRID_SIDE = 285
OFF_G = 142
HASH_MULT = 0x580D7B73

DX = (0, 1, 0, -1)
DY = (1, 0, -1, 0)
VS = "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"


def build_tables():
    bl = np.array([i // 3 for i in range(GRID_SIDE)], dtype=np.uint8)
    rm = np.array([i % 3 for i in range(GRID_SIDE)], dtype=np.uint8)
    empty_board = np.zeros(NB, dtype=np.uint16)
    for r in range(95):
        for c in range(S):
            if r == 0 or r >= 94 or c == 0 or c >= 94:
                empty_board[r * S + c] = 0x200

    del_d = (S, 1, -S, -1)
    tab = np.zeros(12 * 512, dtype=np.uint64)
    ext = np.zeros(12 * 512, dtype=np.uint16)
    mx = 0
    for h in range(4):
        for o in range(3):
            base = (h * 3 + o) * 512
            for bits in range(512):
                r = 0 if h == 0 else (2 if h == 2 else o)
                c = 0 if h == 1 else (2 if h == 3 else o)
                d = h
                b = bits
                n = 0
                g = 0
                m0 = -10
                m1 = -10
                m2 = -10
                m3 = -10
                while True:
                    # Cell (c, r) actually visited during this 3x3 traversal
                    if c + r > m0: m0 = c + r
                    if c - r > m1: m1 = c - r
                    if -c + r > m2: m2 = -c + r
                    if -c - r > m3: m3 = -c - r
                    k = 3 * r + c
                    L = (b >> k) & 1
                    b ^= (1 << k)
                    d = (d + (3 if L else 1)) & 3
                    g = (g << 1) | L
                    n += 1
                    r += DY[d]
                    c += DX[d]
                    if r < 0 or r >= 3 or c < 0 or c >= 3:
                        break
                if n > mx:
                    mx = n
                e = d * 3 + (r if (d & 1) else c)
                dd = del_d[d] & 0xFF
                tab[base + bits] = b | (e << 9) | (n << 13) | (g << 19) | (dd << 56)
                e0 = m0          # 0..4
                e1 = m1 + 2      # 0..4
                e2 = m2 + 2      # 0..4
                e3 = m3 + 4      # 0..4
                assert 0 <= e0 <= 4 and 0 <= e1 <= 4 and 0 <= e2 <= 4 and 0 <= e3 <= 4
                ext[base + bits] = e0 | (e1 << 3) | (e2 << 6) | (e3 << 9) | (d << 12)
    assert mx <= 37

    hash_key = np.zeros(64, dtype=np.uint32)
    for r in range(32):
        w = 0
        for i in range(32):
            L = 1 if VS[(r + i) % 32] == 'L' else 0
            w = ((w << 1) | L) & 0xFFFFFFFF
        slot = ((w * HASH_MULT) & 0xFFFFFFFF) >> 26
        assert hash_key[slot] == 0
        hash_key[slot] = w

    return bl, rm, empty_board, tab, ext, hash_key


class Params(ctypes.Structure):
    _fields_ = [
        ("GAP", ctypes.c_int32),
        ("TMAX", ctypes.c_int32),
        ("MAX_STEPS", ctypes.c_int32),
        ("num_parents", ctypes.c_uint32),
        ("pend_cap", ctypes.c_uint32),
        ("pad", ctypes.c_uint32),
    ]


def _load_nvrtc():
    for sp in site.getsitepackages():
        d = os.path.join(sp, 'nvidia', 'cuda_nvrtc', 'bin')
        dll = os.path.join(d, 'nvrtc64_120_0.dll')
        if os.path.exists(dll):
            os.add_dll_directory(d)
            os.environ["PATH"] = d + os.pathsep + os.environ.get("PATH", "")
            builtins = os.path.join(d, 'nvrtc-builtins64_129.dll')
            if os.path.exists(builtins):
                ctypes.WinDLL(builtins)
            return ctypes.WinDLL(dll)
    raise RuntimeError("nvrtc64_120_0.dll not found (install nvidia-cuda-nvrtc-cu12)")


def _chk(res, msg="CUDA"):
    if res != 0:
        raise RuntimeError(f"{msg} error code {res}")


class CudaFour:
    def __init__(self, blocks=48, threads=512, arch=None,
                 child_burst=64, undo_burst=128, parent_burst=64,
                 pend_cap=2_000_000):
        self.blocks = blocks
        self.threads = threads
        self.num_slots = blocks * threads
        self.pend_cap = pend_cap

        self.cu = ctypes.WinDLL("nvcuda.dll")
        self.nvrtc = _load_nvrtc()
        self._setup_prototypes()

        _chk(self.cu.cuInit(0), "cuInit")
        self.dev = ctypes.c_int(0)
        _chk(self.cu.cuDeviceGet(ctypes.byref(self.dev), 0), "cuDeviceGet")
        if arch is None:  # ask the card which architecture it has (attributes 75 and 76: major and minor)
            v = [ctypes.c_int(0), ctypes.c_int(0)]
            for i in range(2):
                _chk(self.cu.cuDeviceGetAttribute(ctypes.byref(v[i]), 75 + i, self.dev), "cuDeviceGetAttribute")
            arch = f"sm_{v[0].value}{v[1].value}"
        self.ctx = ctypes.c_void_p()
        _chk(self.cu.cuCtxCreate_v2(ctypes.byref(self.ctx), 0, self.dev), "cuCtxCreate")

        cu_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "four_gpu.cu")
        with open(cu_path, "r", encoding="utf-8") as f:
            src = f.read()

        prog = ctypes.c_void_p()
        _chk(self.nvrtc.nvrtcCreateProgram(ctypes.byref(prog), src.encode("utf-8"), b"four_gpu.cu", 0, None, None), "nvrtcCreateProgram")
        opts = [
            f"--gpu-architecture={arch}".encode("utf-8"),
            f"-DCHILD_BURST={child_burst}".encode("utf-8"),
            f"-DUNDO_BURST={undo_burst}".encode("utf-8"),
            f"-DPARENT_BURST={parent_burst}".encode("utf-8"),
        ]
        c_opts = (ctypes.c_char_p * len(opts))(*opts)
        rc = self.nvrtc.nvrtcCompileProgram(prog, len(opts), c_opts)
        log_sz = ctypes.c_size_t()
        self.nvrtc.nvrtcGetProgramLogSize(prog, ctypes.byref(log_sz))
        if log_sz.value > 1:
            log_buf = ctypes.create_string_buffer(log_sz.value)
            self.nvrtc.nvrtcGetProgramLog(prog, log_buf)
            log_txt = log_buf.value.decode("utf-8", errors="replace")
            if rc != 0:
                raise RuntimeError(f"NVRTC compile failed ({rc}):\n{log_txt}")
        if rc != 0:
            raise RuntimeError(f"NVRTC compile failed ({rc})")

        if arch.startswith("sm_"):
            bin_sz = ctypes.c_size_t()
            _chk(self.nvrtc.nvrtcGetCUBINSize(prog, ctypes.byref(bin_sz)), "nvrtcGetCUBINSize")
            bin_buf = ctypes.create_string_buffer(bin_sz.value)
            _chk(self.nvrtc.nvrtcGetCUBIN(prog, bin_buf), "nvrtcGetCUBIN")
        else:
            bin_sz = ctypes.c_size_t()
            _chk(self.nvrtc.nvrtcGetPTXSize(prog, ctypes.byref(bin_sz)), "nvrtcGetPTXSize")
            bin_buf = ctypes.create_string_buffer(bin_sz.value)
            _chk(self.nvrtc.nvrtcGetPTX(prog, bin_buf), "nvrtcGetPTX")
        self.nvrtc.nvrtcDestroyProgram(ctypes.byref(prog))

        self.mod = ctypes.c_void_p()
        _chk(self.cu.cuModuleLoadData(ctypes.byref(self.mod), bin_buf), "cuModuleLoadData")
        self.fn_count = ctypes.c_void_p()
        self.fn_main = ctypes.c_void_p()
        self.fn_batch = ctypes.c_void_p()
        _chk(self.cu.cuModuleGetFunction(ctypes.byref(self.fn_count), self.mod, b"count_quatro_kernel"), "get count")
        _chk(self.cu.cuModuleGetFunction(ctypes.byref(self.fn_main), self.mod, b"quatro_estrada_kernel"), "get main")
        _chk(self.cu.cuModuleGetFunction(ctypes.byref(self.fn_batch), self.mod, b"eval_batch_kernel"), "get batch")

        self.smem_main = 6144 * 8 + 6144 * 2 + 256 * 8   # 63488 B
        self.smem_batch = 6144 * 8 + 6144 * 2            # 61440 B
        _chk(self.cu.cuFuncSetAttribute(self.fn_main, 8, self.smem_main), "set smem main")
        _chk(self.cu.cuFuncSetAttribute(self.fn_batch, 8, self.smem_batch), "set smem batch")

        self.c_P_ptr = ctypes.c_uint64(0)
        sz_p = ctypes.c_size_t(0)
        _chk(self.cu.cuModuleGetGlobal_v2(ctypes.byref(self.c_P_ptr), ctypes.byref(sz_p), self.mod, b"c_P"), "get c_P")
        assert sz_p.value == ctypes.sizeof(Params)

        bl, rm, empty_board, tab, ext, hash_key = build_tables()
        self._copy_to_symbol(b"c_BL", bl)
        self._copy_to_symbol(b"c_RM", rm)
        self._copy_to_symbol(b"c_VAZIO", empty_board)
        self._copy_to_symbol(b"c_HASH_KEY", hash_key)

        self.d_tab = self._alloc(tab.nbytes)
        self._htod(self.d_tab, tab)
        self.d_ext = self._alloc(ext.nbytes)
        self._htod(self.d_ext, ext)

        self.d_boards = self._alloc(self.num_slots * BOARD_STRIDE * 2)
        self.d_vis = self._alloc(self.num_slots * VIS_WORDS * 4)
        self.d_undo = self._alloc(self.num_slots * UNDO_STRIDE * 4)
        self.d_walk = self._alloc(self.num_slots * 64)
        self.d_next = self._alloc(4)
        self.d_hist = self._alloc(256 * 8)
        self.d_stats = self._alloc(8 * 8)
        self.d_pend = self._alloc(pend_cap * DT_PEND.itemsize)
        self.d_parents = ctypes.c_uint64(0)
        self.parents_cap = 0

        self.vram_bytes = (
            tab.nbytes + ext.nbytes
            + self.num_slots * (BOARD_STRIDE * 2 + VIS_WORDS * 4 + UNDO_STRIDE * 4 + 64)
            + 4 + 256 * 8 + 8 * 8
            + pend_cap * DT_PEND.itemsize
        )

    def func_info(self):
        info = {}
        for name, aid in [('MAX_THREADS', 0), ('LOCAL_BYTES', 3), ('NUM_REGS', 4)]:
            v = ctypes.c_int()
            self.cu.cuFuncGetAttribute(ctypes.byref(v), aid, self.fn_main)
            info[name] = v.value
        return info

    def _setup_prototypes(self):
        cu, nv = self.cu, self.nvrtc
        vp, u64, sz, i32, u32 = ctypes.c_void_p, ctypes.c_uint64, ctypes.c_size_t, ctypes.c_int, ctypes.c_uint
        nv.nvrtcCreateProgram.argtypes = [ctypes.POINTER(vp), ctypes.c_char_p, ctypes.c_char_p, i32, vp, vp]
        nv.nvrtcCompileProgram.argtypes = [vp, i32, ctypes.POINTER(ctypes.c_char_p)]
        nv.nvrtcGetProgramLogSize.argtypes = [vp, ctypes.POINTER(sz)]
        nv.nvrtcGetProgramLog.argtypes = [vp, ctypes.c_char_p]
        nv.nvrtcGetCUBINSize.argtypes = [vp, ctypes.POINTER(sz)]
        nv.nvrtcGetCUBIN.argtypes = [vp, ctypes.c_char_p]
        nv.nvrtcGetPTXSize.argtypes = [vp, ctypes.POINTER(sz)]
        nv.nvrtcGetPTX.argtypes = [vp, ctypes.c_char_p]
        nv.nvrtcDestroyProgram.argtypes = [ctypes.POINTER(vp)]
        cu.cuInit.argtypes = [u32]
        cu.cuDeviceGet.argtypes = [ctypes.POINTER(i32), i32]
        cu.cuCtxCreate_v2.argtypes = [ctypes.POINTER(vp), u32, i32]
        cu.cuCtxDestroy_v2.argtypes = [vp]
        cu.cuCtxSynchronize.argtypes = []
        cu.cuModuleLoadData.argtypes = [ctypes.POINTER(vp), vp]
        cu.cuModuleUnload.argtypes = [vp]
        cu.cuModuleGetFunction.argtypes = [ctypes.POINTER(vp), vp, ctypes.c_char_p]
        cu.cuModuleGetGlobal_v2.argtypes = [ctypes.POINTER(u64), ctypes.POINTER(sz), vp, ctypes.c_char_p]
        cu.cuFuncSetAttribute.argtypes = [vp, i32, i32]
        cu.cuFuncGetAttribute.argtypes = [ctypes.POINTER(i32), i32, vp]
        cu.cuMemAlloc_v2.argtypes = [ctypes.POINTER(u64), sz]
        cu.cuMemFree_v2.argtypes = [u64]
        cu.cuMemsetD8_v2.argtypes = [u64, ctypes.c_ubyte, sz]
        cu.cuMemcpyHtoD_v2.argtypes = [u64, vp, sz]
        cu.cuMemcpyDtoH_v2.argtypes = [vp, u64, sz]
        cu.cuLaunchKernel.argtypes = [vp, u32, u32, u32, u32, u32, u32, u32, vp, ctypes.POINTER(vp), vp]

    def _alloc(self, nbytes):
        ptr = ctypes.c_uint64(0)
        _chk(self.cu.cuMemAlloc_v2(ctypes.byref(ptr), nbytes), f"cuMemAlloc({nbytes})")
        return ptr

    def _htod(self, dptr, arr):
        arr = np.ascontiguousarray(arr)
        _chk(self.cu.cuMemcpyHtoD_v2(dptr, arr.ctypes.data, arr.nbytes), "cuMemcpyHtoD")

    def _dtoh(self, arr, dptr, nbytes=None):
        nbytes = arr.nbytes if nbytes is None else nbytes
        if nbytes > 0:
            _chk(self.cu.cuMemcpyDtoH_v2(arr.ctypes.data, dptr, nbytes), "cuMemcpyDtoH")

    def _memset0(self, dptr, nbytes):
        _chk(self.cu.cuMemsetD8_v2(dptr, 0, nbytes), "cuMemsetD8")

    def _copy_to_symbol(self, name, arr):
        dptr = ctypes.c_uint64(0)
        sz = ctypes.c_size_t(0)
        _chk(self.cu.cuModuleGetGlobal_v2(ctypes.byref(dptr), ctypes.byref(sz), self.mod, name), f"cuModuleGetGlobal({name})")
        assert sz.value == arr.nbytes
        self._htod(dptr, arr)

    def _ensure_parents_buf(self, nbytes):
        if nbytes > self.parents_cap:
            if self.d_parents.value:
                self.cu.cuMemFree_v2(self.d_parents)
            cap = max(nbytes, 1_000_000)
            self.d_parents = self._alloc(cap)
            self.parents_cap = cap

    def count_four(self, triples, chunk=2_000_000, GAP=2100, TMAX=9000):
        total = len(triples)
        self._ensure_parents_buf(min(total, chunk) * DT_TRIPLE.itemsize)
        stats_buf = np.zeros(8, dtype=np.uint64)
        done = 0
        children = 0
        t0 = time.perf_counter()
        for start in range(0, total, chunk):
            sub = np.ascontiguousarray(triples[start:start + chunk], dtype=DT_TRIPLE)
            self._htod(self.d_parents, sub)
            self._memset0(self.d_next, 4)
            self._memset0(self.d_stats, 8 * 8)
            params = Params(GAP, TMAX, 200000, len(sub), 0, 0)
            _chk(self.cu.cuMemcpyHtoD_v2(self.c_P_ptr, ctypes.byref(params), ctypes.sizeof(params)), "htod c_P")
            arg_vals = [self.d_parents, self.d_boards, self.d_vis, self.d_next, self.d_stats]
            c_args = (ctypes.c_void_p * len(arg_vals))(*[ctypes.addressof(a) for a in arg_vals])
            _chk(self.cu.cuLaunchKernel(self.fn_count, self.blocks, 1, 1, self.threads, 1, 1, 0, None, c_args, None), "launch count")
            _chk(self.cu.cuCtxSynchronize(), "sync count")
            self._dtoh(stats_buf, self.d_stats)
            done += int(stats_buf[0])
            children += int(stats_buf[1])
        return done, children, time.perf_counter() - t0

    def run_triples(self, triples, GAP=2100, TMAX=9000, MAX_STEPS=200000):
        sub = np.ascontiguousarray(triples, dtype=DT_TRIPLE)
        n_sub = len(sub)
        if n_sub == 0:
            return {'parents': 0, 'children': 0, 'steps': 0, 'ok': 0, 'pend_tot': 0,
                    'pend': np.empty(0, dtype=DT_PEND), 'pend_dropped': 0,
                    'max_t_start': 0, 'hist': np.zeros(256, dtype=np.uint64), 'elapsed_s': 0.0}
        t0 = time.perf_counter()
        self._ensure_parents_buf(n_sub * DT_TRIPLE.itemsize)
        self._htod(self.d_parents, sub)
        self._memset0(self.d_next, 4)
        self._memset0(self.d_hist, 256 * 8)
        self._memset0(self.d_stats, 8 * 8)
        params = Params(GAP, TMAX, MAX_STEPS, n_sub, self.pend_cap, 0)
        _chk(self.cu.cuMemcpyHtoD_v2(self.c_P_ptr, ctypes.byref(params), ctypes.sizeof(params)), "htod c_P")

        arg_vals = [
            self.d_parents, self.d_tab, self.d_ext,
            self.d_boards, self.d_vis, self.d_undo, self.d_walk,
            self.d_next, self.d_hist, self.d_stats, self.d_pend,
        ]
        c_args = (ctypes.c_void_p * len(arg_vals))(*[ctypes.addressof(a) for a in arg_vals])
        _chk(self.cu.cuLaunchKernel(
            self.fn_main, self.blocks, 1, 1, self.threads, 1, 1, self.smem_main, None, c_args, None
        ), "launch main")
        _chk(self.cu.cuCtxSynchronize(), "sync main")

        hist_buf = np.zeros(256, dtype=np.uint64)
        stats_buf = np.zeros(8, dtype=np.uint64)
        self._dtoh(hist_buf, self.d_hist)
        self._dtoh(stats_buf, self.d_stats)

        pend_tot = int(stats_buf[4])
        n_copy = min(pend_tot, self.pend_cap)
        pend = np.empty(n_copy, dtype=DT_PEND)
        if n_copy > 0:
            self._dtoh(pend, self.d_pend, n_copy * DT_PEND.itemsize)

        return {
            'parents': int(stats_buf[0]),
            'children': int(stats_buf[1]),
            'steps': int(stats_buf[2]),
            'ok': int(stats_buf[3]),
            'pend_tot': pend_tot,
            'pend': pend,
            'pend_dropped': int(stats_buf[5]),
            'max_t_start': int(stats_buf[6]),
            'hist': hist_buf,
            'elapsed_s': time.perf_counter() - t0,
        }

    def eval_batch(self, coords_list, MAX_STEPS=200000):
        n = len(coords_list)
        items = np.zeros(n, dtype=DT_BATCH_ITEM)
        for i, cs in enumerate(coords_list):
            items[i]['k'] = len(cs)
            for j, (x, y) in enumerate(cs):
                items[i]['xy'][2 * j] = x
                items[i]['xy'][2 * j + 1] = y
        d_items = self._alloc(items.nbytes)
        d_res = self._alloc(n * DT_BATCH_RES.itemsize)
        try:
            self._htod(d_items, items)
            self._memset0(self.d_next, 4)
            params = Params(2100, 9000, MAX_STEPS, n, 0, 0)
            _chk(self.cu.cuMemcpyHtoD_v2(self.c_P_ptr, ctypes.byref(params), ctypes.sizeof(params)), "htod c_P")
            arg_vals = [d_items, self.d_tab, self.d_ext, self.d_boards, self.d_undo, self.d_next, d_res]
            c_args = (ctypes.c_void_p * len(arg_vals))(*[ctypes.addressof(a) for a in arg_vals])
            _chk(self.cu.cuLaunchKernel(
                self.fn_batch, self.blocks, 1, 1, self.threads, 1, 1, self.smem_batch, None, c_args, None
            ), "launch batch")
            _chk(self.cu.cuCtxSynchronize(), "sync batch")
            res = np.empty(n, dtype=DT_BATCH_RES)
            self._dtoh(res, d_res)
            return res
        finally:
            self.cu.cuMemFree_v2(d_items)
            self.cu.cuMemFree_v2(d_res)

    def close(self):
        for attr in ("d_tab", "d_ext", "d_boards", "d_vis", "d_undo", "d_walk",
                     "d_next", "d_hist", "d_stats", "d_pend", "d_parents"):
            ptr = getattr(self, attr, None)
            if ptr is not None and ptr.value:
                self.cu.cuMemFree_v2(ptr)
                setattr(self, attr, ctypes.c_uint64(0))
        if getattr(self, "mod", None):
            self.cu.cuModuleUnload(self.mod)
            self.mod = None
        if getattr(self, "ctx", None):
            self.cu.cuCtxDestroy_v2(self.ctx)
            self.ctx = None

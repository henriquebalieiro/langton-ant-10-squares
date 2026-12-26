"""
Verification suite for the four-black-square search (gen_triples, four_gpu.cu, sim_cpu).
Validates:
  1. Exact family counts: 47,448,170 triples and 15,140,616,345 four-square starts.
  2. Twenty known non-highway spirals (17 with 10 squares, 2 with 9, and Naskrecki's 9)
     -> none passes the highway test; plus two positive controls (empty board -> step 9,977;
     decoy -> step 51,292).
  3. 1:1 consistency between the main GPU kernel (run_triples) and the standalone CPU
     simulator (sim_cpu) on a batch of 30 triples.
  4. 100,000 random four-square starts: GPU vs standalone CPU simulator -> 0 differences
     in the highway start step.
  5. Speed benchmark on 40,000 triples (~12.8M starts).

Usage:
  python tests.py [--quick] [--triples-file PATH] [--sim-cpu PATH] [--gen-triples PATH]
    --quick runs steps 2 and 3 only (20 spirals + 2 controls + 30 triples), using minimal GPU time.
"""
import argparse
import json
import os
import subprocess
import sys
import time
import numpy as np

BASE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, BASE)
from cuda_four import CudaFour, DT_TRIPLE

DX = (0, 1, 0, -1)
DY = (1, 0, -1, 0)
VS = "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"
ROTS = set()
for _r in range(32):
    _w = 0
    for _i in range(32):
        _w = ((_w << 1) | (1 if VS[(_r + _i) % 32] == 'L' else 0)) & 0xFFFFFFFF
    ROTS.add(_w)

# The 17 ten-square starts and 3 nine-square starts (all known to avoid the highway forever)
KNOWN_SPIRALS_10 = [
    "2,0 3,3 -2,1 7,-2 7,-1 4,7 1,9 10,-2 12,-1 12,0",
    "2,0 3,3 -2,1 7,-2 7,-1 4,7 1,9 10,-2 12,0 11,1",
    "2,0 3,3 -2,1 7,-2 7,-1 4,7 1,9 10,-1 9,1 9,5",
    "2,0 3,3 -2,1 7,-2 7,-1 4,7 1,9 9,1 12,-2 13,1",
    "2,0 3,3 -2,1 7,-2 7,-1 4,7 1,9 9,1 12,0 12,1",
    "2,0 3,3 -2,1 7,-1 4,7 1,9 9,-4 9,1 12,-2 13,1",
    "2,0 3,3 -2,1 7,-1 4,7 1,9 9,-4 9,1 12,0 12,1",
    "2,0 3,3 -2,1 7,-2 7,-1 4,7 1,9 10,-2 12,4 12,5",
    "2,0 3,3 -2,1 7,-2 7,-1 4,7 1,9 10,-2 12,2 12,5",
    "2,0 3,3 -2,1 7,-2 7,-1 4,7 1,9 9,1 13,0 15,1",
    "2,0 3,3 -2,1 7,-2 7,-1 4,7 1,9 9,1 12,-2 15,1",
    "2,0 3,3 -2,1 7,-1 4,7 1,9 9,-4 9,1 13,0 15,1",
    "2,0 3,3 -2,1 7,-1 4,7 1,9 9,-4 9,1 12,-2 15,1",
    "2,0 3,3 -2,1 7,-2 7,-1 4,7 1,9 10,-2 13,4 15,5",
    "2,0 3,3 -2,1 7,-2 7,-1 4,7 1,9 10,-2 9,5 10,3",
    "2,0 3,3 -2,1 7,-2 7,-1 4,7 1,9 9,3 10,3 10,-2",
    "2,0 3,3 -2,1 7,-1 4,7 1,9 8,4 7,5 9,-4 9,0",
]
KNOWN_SPIRALS_9 = [
    ("9sq_1", "-2,1 3,4 4,4 5,5 4,7 7,11 6,11 5,8 2,7"),
    ("9sq_2", "-2,1 3,4 4,4 5,5 4,7 5,10 5,8 2,7 5,14"),
    ("9sq_naskrecki", "-2,1 2,7 3,4 3,14 4,4 4,7 4,11 5,5 5,8"),
]
DECOY_HIGHWAY = "-2,1 -42,37 -39,42 -32,41 -33,44 -22,47 -31,50 -35,21 -6,9"


def parse_coords(s):
    return [tuple(map(int, c.split(","))) for c in s.split()]


def expand_triple_py(triple):
    """Expand one triple in pure Python to produce its valid four-square children (independent of CUDA)."""
    xy = [(int(triple['xy'][2 * i]), int(triple['xy'][2 * i + 1])) for i in range(3)]
    tl = int(triple['tl'])
    b = set(xy)
    vis = set()
    x = y = d = t = lastw = 0
    h = 0x9E3779B97F4A7C15
    out = []
    while t <= 9000 and t <= max(tl, lastw) + 2100 and -64 <= x <= 64 and -64 <= y <= 64:
        if (x, y) not in vis and t > tl:
            out.append(xy + [(x, y)])
        vis.add((x, y))
        L = 1 if (x, y) in b else 0
        if L:
            b.remove((x, y))
            d = (d + 3) & 3
        else:
            b.add((x, y))
            d = (d + 1) & 3
        h = ((h << 1) | L) & 0xFFFFFFFFFFFFFFFF
        x += DX[d]
        y += DY[d]
        t += 1
        if ((h ^ (h >> 32)) & 0xFFFFFF) == 0 and (h & 0xFFFFFFFF) in ROTS:
            lastw = t
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--quick", action="store_true", help="Run only spirals/controls + 30-triple GPU vs CPU check")
    ap.add_argument("--triples-file", default=os.path.join(BASE, "triples.bin"))
    ap.add_argument("--sim-cpu", default=os.path.join(BASE, "sim_cpu.exe"))
    ap.add_argument("--gen-triples", default=os.path.join(BASE, "gen_triples.exe"))
    ap.add_argument("--work-dir", default=BASE)
    ap.add_argument("--no-summary", action="store_true")
    args = ap.parse_args()

    t_all = time.perf_counter()
    if not os.path.exists(args.triples_file):
        print("[0] Generating triples.bin with gen_triples...")
        subprocess.run([args.gen_triples, args.triples_file, "4"], check=True)

    triples = np.memmap(args.triples_file, dtype=DT_TRIPLE, mode='r')
    n_triples = len(triples)
    print(f"[1] triples file: {n_triples:,} triples (expected 47,448,170)")
    assert n_triples == 47_448_170, f"n_triples={n_triples} != 47448170"

    m = CudaFour(blocks=48, threads=512)
    print(f"    CUDA engine ready | VRAM={m.vram_bytes/1e6:.1f} MB | info={m.func_info()}")

    try:
        children4 = None
        if not args.quick:
            done, children4, dt_cnt = m.count_four(triples, chunk=4_000_000)
            print(f"[1] GPU count: {done:,} triples -> {children4:,} four-square starts in {dt_cnt:.2f}s")
            assert done == 47_448_170, f"done={done}"
            assert children4 == 15_140_616_345, f"children4={children4} != 15140616345"
            print("    OK! Both totals match exactly (47,448,170 and 15,140,616,345).")

        # 2. Twenty known non-highway spirals + two positive controls
        esp = [("empty_board", [])]
        for i, line in enumerate(KNOWN_SPIRALS_10, 1):
            esp.append((f"10sq_{i:02d}", parse_coords(line)))
        for name, line in KNOWN_SPIRALS_9:
            esp.append((name, parse_coords(line)))
        esp.append(("control_decoy", parse_coords(DECOY_HIGHWAY)))

        res_esp = m.eval_batch([c for _, c in esp], MAX_STEPS=200000)
        print("[2] Checking 20 known non-highway spirals + 2 positive controls:")
        assert res_esp[0]['status'] == 0 and res_esp[0]['t_start'] == 9977, f"empty_board failed: {res_esp[0]}"
        assert res_esp[-1]['status'] == 0 and res_esp[-1]['t_start'] == 51292, f"decoy failed: {res_esp[-1]}"
        for idx in range(1, 21):
            nm = esp[idx][0]
            r = res_esp[idx]
            assert r['status'] != 0, f"FAIL: spiral {nm} falsely marked as highway! {r}"
        print("    OK! 20/20 spirals did not pass; empty_board=9977 and decoy=51292 matched.")

        # 3. 1:1 consistency of the main kernel (run_triples) against sim_cpu on 30 triples
        print("[3] Checking main GPU kernel (run_triples) against sim_cpu on 30 triples...")
        rng = np.random.default_rng(20261226)
        idxs30 = np.sort(rng.choice(n_triples, 30, replace=False))
        sub30 = np.array(triples[idxs30])
        r30 = m.run_triples(sub30, MAX_STEPS=200000)
        children30 = []
        for tr in sub30:
            children30.extend(expand_triple_py(tr))
        assert len(children30) == r30['children'], f"children30 {len(children30)} != GPU {r30['children']}"
        in30 = os.path.join(args.work_dir, "_t30_in.txt")
        out30 = os.path.join(args.work_dir, "_t30_out.txt")
        with open(in30, "w", encoding="utf-8") as f:
            for i, cs in enumerate(children30):
                f.write(f"{i} | " + " ".join(f"{a},{b}" for a, b in cs) + "\n")
        subprocess.run([args.sim_cpu, "check", "200000", "512", "4", in30, out30], check=True)
        cpu30_max = 0
        cpu30_ok = 0
        with open(out30, encoding="utf-8") as f:
            for line in f:
                p = [x.strip() for x in line.split("|")]
                if p[1] == "OK":
                    cpu30_ok += 1
                    ti = int(p[2])
                    if ti > cpu30_max:
                        cpu30_max = ti
        assert cpu30_ok == len(children30), f"cpu30_ok={cpu30_ok} != {len(children30)}"
        assert r30['ok'] + r30['pend_tot'] == r30['children']
        if r30['pend_tot'] == 0:
            assert r30['max_t_start'] == cpu30_max, f"max_t_start GPU {r30['max_t_start']} != CPU {cpu30_max}"
        print(f"    OK! {r30['children']:,} starts (ok={r30['ok']:,}, pend={r30['pend_tot']}), max_t_start GPU={r30['max_t_start']} == CPU={cpu30_max}")

        if args.quick:
            print(f"\n=== QUICK TEST PASSED in {time.perf_counter() - t_all:.2f}s ===")
            return

        # 4. 100,000 random four-square starts: GPU vs sim_cpu (0 differences)
        print("[4] Sampling 100,000 four-square starts for GPU vs sim_cpu comparison...")
        t_sort = time.perf_counter()
        sample_100k = []
        chosen_triples = rng.choice(n_triples, 4000, replace=False)
        for tid in chosen_triples:
            fs = expand_triple_py(triples[int(tid)])
            if not fs:
                continue
            k_take = min(len(fs), 35)
            pick = rng.choice(len(fs), k_take, replace=False)
            for j in pick:
                sample_100k.append(fs[int(j)])
                if len(sample_100k) >= 100_000:
                    break
            if len(sample_100k) >= 100_000:
                break
        assert len(sample_100k) == 100_000
        print(f"    Sampled 100,000 starts in {time.perf_counter()-t_sort:.2f}s. Running on GPU...")

        t_gpu = time.perf_counter()
        gpu_100k = m.eval_batch(sample_100k, MAX_STEPS=200000)
        dt_gpu = time.perf_counter() - t_gpu
        print(f"    GPU finished 100,000 in {dt_gpu:.2f}s. Running on CPU (sim_cpu, 4 threads)...")

        in100k = os.path.join(args.work_dir, "_t100k_in.txt")
        out100k = os.path.join(args.work_dir, "_t100k_out.txt")
        with open(in100k, "w", encoding="utf-8") as f:
            for i, cs in enumerate(sample_100k):
                f.write(f"{i} | " + " ".join(f"{a},{b}" for a, b in cs) + "\n")
        t_cpu = time.perf_counter()
        subprocess.run([args.sim_cpu, "check", "200000", "512", "4", in100k, out100k], check=True)
        dt_cpu = time.perf_counter() - t_cpu
        print(f"    sim_cpu finished 100,000 in {dt_cpu:.2f}s. Comparing...")

        diffs = 0
        gpu_pend = 0
        cpu_pend = 0
        first_diffs = []
        with open(out100k, encoding="utf-8") as f:
            for i, line in enumerate(f):
                p = [x.strip() for x in line.split("|")]
                st_c = p[1]
                ti_c = int(p[2])
                st_g = int(gpu_100k[i]['status'])
                ti_g = int(gpu_100k[i]['t_start'])
                if st_c != "OK":
                    cpu_pend += 1
                if st_g != 0:
                    gpu_pend += 1
                    continue
                if st_c != "OK" or ti_g != ti_c:
                    diffs += 1
                    if len(first_diffs) < 10:
                        first_diffs.append((i, sample_100k[i], st_g, ti_g, st_c, ti_c))

        print(f"    100k result: diffs={diffs} | gpu_ok={100000 - gpu_pend:,} | gpu_pend_to_cpu={gpu_pend} | cpu_pend={cpu_pend}")
        for d in first_diffs:
            print("    DIFF:", d)
        assert diffs == 0, f"ERROR: {diffs} differences in 100,000 starts!"
        print("    OK! 0 differences across 100,000 random starts.")

        # 5. Speed benchmark on 40,000 spread triples (~12.8M starts)
        print("[5] Measuring speed on 40,000 spread triples (~12.8M starts)...")
        bench_idx = np.sort(rng.choice(n_triples, 40_000, replace=False))
        bench_triples = np.array(triples[bench_idx])
        rb = m.run_triples(bench_triples, MAX_STEPS=200000)
        rate_m = (rb['children'] / rb['elapsed_s']) / 1e6
        gsteps_s = (rb['steps'] / rb['elapsed_s']) / 1e9
        eta_s = 15_140_616_345 / (rb['children'] / rb['elapsed_s'])
        eta_h = eta_s / 3600.0
        pend_rate = rb['pend_tot'] / max(1, rb['children'])
        proj_pend = int(pend_rate * 15_140_616_345)
        print(f"    40,000 triples -> {rb['children']:,} starts in {rb['elapsed_s']:.2f}s | {rate_m:.2f}M starts/s | {gsteps_s:.2f}G steps/s")
        print(f"    ok={rb['ok']:,} | pend={rb['pend_tot']:,} ({100*pend_rate:.4f}%, projected {proj_pend:,} to CPU) | max_t_start={rb['max_t_start']:,}")
        print(f"    Estimated full run time: {eta_h:.2f} hours ({eta_s/60:.1f} min)")

        for p in (in30, out30, in100k, out100k):
            if os.path.exists(p):
                os.remove(p)

        summary = {
            "ok": True,
            "n_triples": int(n_triples),
            "n_four": int(children4),
            "spirals_20_rejected": True,
            "positive_controls_ok": True,
            "sample_100k_diffs": int(diffs),
            "sample_100k_gpu_ok": int(100000 - gpu_pend),
            "sample_100k_gpu_pend": int(gpu_pend),
            "bench_children": int(rb['children']),
            "bench_elapsed_s": round(rb['elapsed_s'], 3),
            "bench_M_starts_s": round(rate_m, 3),
            "bench_G_steps_s": round(gsteps_s, 3),
            "bench_pend_tot": int(rb['pend_tot']),
            "projected_pend_cpu": int(proj_pend),
            "eta_hours": round(eta_h, 2),
            "vram_mb": round(m.vram_bytes / 1e6, 1),
            "total_test_time_s": round(time.perf_counter() - t_all, 2),
        }
        if not args.no_summary:
            with open(os.path.join(args.work_dir, "tests_summary.json"), "w", encoding="utf-8") as f:
                json.dump(summary, f, indent=2)
        print("\n=== ALL TESTS PASSED ===")
        print(json.dumps(summary, indent=2))
    finally:
        m.close()


if __name__ == "__main__":
    main()

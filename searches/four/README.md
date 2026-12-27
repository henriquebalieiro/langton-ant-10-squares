# Four-square search programs

These programs check every start of four black squares in the search family defined in [searches/README.md](../README.md#2-four-squares-151-billion-starts-and-every-one-reaches-the-highway):

- Each new black square is placed on a white square at the moment the ant reads it for the first time.
- Step number at most `9,000`, inside `-64 <= x, y <= 64`, and at most `2,100` steps after the previous square **or** after the last moment the ant was building a straight wall, whichever is later (`t <= max(t_prev, t_last_wall) + 2100`).
- Total: `47,448,170` beginnings of three squares (`triples.bin`) and `15,140,616,345` starts of four squares.

## Files

- `gen_triples.c` — Step-by-step C generator (no 3x3 tables) for all `47,448,170` three-square beginnings (`triples.bin`, 8 bytes per record, ~380 MB).
- `four_gpu.cu` — CUDA engine on a `285 × 285` grid (`95 × 95` blocks of `3 × 3` cells, usable radius `[-139, +139]`). Certifies the highway step-by-step over **4 periods of 104 turns** with diagonal strip width `< 16` (`max_u - min_u < 16`) strictly ahead of all prior squares, then reverse-steps to recover the exact highway start step. Any start that leaves the grid, overflows the undo buffer, or exceeds `200,000` steps is saved to `pend_gpu.bin`.
- `cuda_four.py` — Python wrapper that compiles `four_gpu.cu` at runtime via NVRTC (`nvrtc64_120_0.dll`) and launches kernels through the CUDA driver (`nvcuda.dll`).
- `sim_cpu.c` — Standalone step-by-step CPU simulator (no 3x3 tables). Used both as an independent oracle and as the large-grid fallback (`2049 × 2049` up to `1,000,000` steps, then `4097 × 4097` up to `5,000,000` steps). Certifies the highway over **6 periods of 104 turns** with diagonal strip width `< 12` (`max_u - min_u < 12`) strictly ahead of all prior squares.
- `four.py` — Full search driver with checkpoint/resume (`state.json`, `pend_gpu.bin`, `result.json`, `progress.txt`). Reads and writes only inside this folder.
- `tests.py` — Verification suite (exact counts, 20 known non-highway spirals, 2 positive controls, 30-triple main-kernel check against `sim_cpu`, 100,000 random starts GPU vs CPU, and speed benchmark).

## Hardware and memory requirements

- **Graphics card:** one that runs CUDA (the full run takes about 8 hours on one card). Uses about 1 GB of its memory (plus ~32 MB for the pending buffer). The program asks the card for its architecture. To compile for another one, pass `arch="sm_XX"` (or `"compute_XX"`) to `CudaFour(...)` in `cuda_four.py`.
- **Memory and disk:** about 1 to 2 GB of memory and 400 MB of disk (`triples.bin` + `pend_gpu.bin`). `gen_triples` and `sim_cpu` use up to 4 threads.
- **Environment:** Written for Windows (uses `<windows.h>`, `nvcuda.dll`, and `nvrtc64_120_0.dll` from Python package `nvidia-cuda-nvrtc-cu12`, plus `numpy`).

## Build and run

Compile the two C programs with GCC (MinGW-w64):

```bash
gcc -O3 -march=native -static -pthread gen_triples.c -o gen_triples.exe
gcc -O3 -march=native -static -pthread sim_cpu.c -o sim_cpu.exe
```

Run the full search (automatically generates `triples.bin` if absent, runs the GPU pass, then finishes all pending starts on the CPU):

```bash
python four.py
```

Run the verification suite (use `--quick` for a fast check of the 20 spirals, 2 controls, and 30 triples):

```bash
python tests.py
python tests.py --quick
```

Run the standalone CPU simulator directly on a text list of starts:

```bash
sim_cpu.exe check 1000000 1024 4 input.txt output.txt
```

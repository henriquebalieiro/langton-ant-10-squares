"""
Four black squares search driver: checks all 47,448,170 triples -> 15,140,616,345 starts
of four black squares in the search family, following every start until the highway is
guaranteed to go on forever.

Family rule (each new black square placed on a white square read for the first time):
  - step t <= 9,000
  - inside the box -64 <= x, y <= 64
  - at most 2,100 steps after the previous square or after the last moment the ant was
    building a straight wall, whichever is later: t <= max(tl, lastw) + 2,100.

Guaranteed-highway criterion:
  - GPU (four_gpu.cu): 4 equal periods of 104 turns verified step-by-step, displacement
    (+-2, +-2) and same heading each period, diagonal strip width < 16 (max_u - min_u < 16),
    and the 4th period strictly ahead of all prior visited cells and initial black squares
    (min_u > M_before(T_trig) and min_u > M_before(T_trig - 312) + 12).
  - CPU (sim_cpu.c): 6 equal periods of 104 turns, displacement (+-2, +-2) and same heading,
    diagonal strip width < 12 (max_u - min_u < 12), and min_u > M_before(T_gar - 624) + 12.

Any start that leaves the GPU grid ([-139, +139]), overflows the undo buffer, or exceeds
200,000 steps is written to pend_gpu.bin and re-run on the CPU (sim_cpu.exe, up to 4 threads)
on a large grid until the highway is guaranteed. Reads and writes only inside its own folder.
"""
import json
import os
import subprocess
import sys
import time
import numpy as np

BASE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, BASE)

from cuda_four import CudaFour, DT_TRIPLE, DT_PEND

# Optional import of repository prove.py if a candidate survives 5M CPU steps
_REPO_ROOT = os.path.abspath(os.path.join(BASE, "..", ".."))
if os.path.exists(os.path.join(_REPO_ROOT, "prove.py")):
    sys.path.insert(0, _REPO_ROOT)
try:
    from prove import prove as _prove_start
except Exception:
    _prove_start = None

TRIPLES_BIN = os.path.join(BASE, "triples.bin")
GEN_TRIPLES = os.path.join(BASE, "gen_triples.exe")
SIM_CPU = os.path.join(BASE, "sim_cpu.exe")
STATE_JSON = os.path.join(BASE, "state.json")
PEND_BIN = os.path.join(BASE, "pend_gpu.bin")
PROGRESS_TXT = os.path.join(BASE, "progress.txt")
RESULT_JSON = os.path.join(BASE, "result.json")
CANDIDATES_TXT = os.path.join(BASE, "candidates_no_highway.txt")

EXPECTED_TRIPLES = 47_448_170
EXPECTED_STARTS = 15_140_616_345
BATCH_TRIPLES = 100_000  # ~32M four-square starts per batch


def safe_replace(tmp, dst, retries=600):
    """On Windows, os.replace can raise PermissionError if another program has dst open; wait and retry (up to 60s)."""
    for i in range(retries):
        try:
            os.replace(tmp, dst)
            return
        except PermissionError:
            if i == retries - 1:
                raise
            time.sleep(0.1)


def log(msg):
    line = time.strftime("%Y-%m-%d %H:%M:%S ") + msg
    print(line, flush=True)
    with open(PROGRESS_TXT, "a", encoding="utf-8") as f:
        f.write(line + "\n")


def save_state(st):
    tmp = STATE_JSON + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(st, f, indent=2)
    safe_replace(tmp, STATE_JSON)


def load_state():
    if os.path.exists(STATE_JSON):
        with open(STATE_JSON, "r", encoding="utf-8") as f:
            return json.load(f)
    return {
        "phase": "gpu",
        "idx_triple": 0,
        "n_triples_total": 0,
        "children_total": 0,
        "gpu_ok": 0,
        "gpu_pend": 0,
        "steps_total": 0,
        "max_t_start_gpu": 0,
        "hist_t_start": [0] * 256,
        "gpu_time_s": 0.0,
        "cpu_processed": 0,
        "cpu_ok": 0,
        "cpu_max_t_start": 0,
        "candidates": [],
        "proved": [],
        "done": False,
    }


def sync_pending_file(st):
    """On resume, truncate pend_gpu.bin to 16 * gpu_pend bytes so interrupted batches leave no trailing duplicates."""
    expected_bytes = int(st["gpu_pend"]) * DT_PEND.itemsize
    if not os.path.exists(PEND_BIN):
        if expected_bytes > 0:
            raise RuntimeError(f"Missing {PEND_BIN}: expected {expected_bytes} bytes for {st['gpu_pend']} pending starts")
        return
    actual_bytes = os.path.getsize(PEND_BIN)
    if actual_bytes > expected_bytes:
        log(f"[RESUME] Truncating pend_gpu.bin from {actual_bytes:,} to {expected_bytes:,} bytes (16 * {st['gpu_pend']:,})")
        with open(PEND_BIN, "r+b") as fp:
            fp.truncate(expected_bytes)
    elif actual_bytes < expected_bytes:
        raise RuntimeError(f"pend_gpu.bin is shorter than state.json: {actual_bytes} < {expected_bytes}")


def sums_verified(st):
    """Return True only when the search completed all 15,140,616,345 starts and every count closes."""
    total_ok = int(st["gpu_ok"]) + int(st["cpu_ok"])
    hist_sum = sum(int(v) for v in st["hist_t_start"])
    return bool(
        st["done"]
        and int(st["n_triples_total"]) == EXPECTED_TRIPLES
        and int(st["idx_triple"]) == EXPECTED_TRIPLES
        and int(st["children_total"]) == EXPECTED_STARTS
        and int(st["gpu_ok"]) + int(st["gpu_pend"]) == int(st["children_total"])
        and int(st["cpu_processed"]) == int(st["gpu_pend"])
        and int(st["cpu_ok"]) == int(st["gpu_pend"])
        and total_ok == EXPECTED_STARTS
        and hist_sum == total_ok
        and len(st["candidates"]) == 0
    )


def run_pending_cpu(st):
    """Re-run on CPU (large grid, up to 4 threads) all starts deferred to pend_gpu.bin."""
    sync_pending_file(st)
    if not os.path.exists(PEND_BIN) or os.path.getsize(PEND_BIN) == 0:
        log("[CPU] No pending GPU starts to re-run.")
        st["cpu_processed"] = 0
        st["cpu_ok"] = 0
        st["phase"] = "done"
        st["done"] = True
        save_state(st)
        return

    pends = np.fromfile(PEND_BIN, dtype=DT_PEND)
    n_tot = len(pends)
    if n_tot != int(st["gpu_pend"]):
        raise RuntimeError(f"pend_gpu.bin record count mismatch: {n_tot} != {st['gpu_pend']}")
    log(f"[CPU] Re-running {n_tot:,} pending starts on large grid (up to 4 threads)...")

    start = int(st.get("cpu_processed", 0))
    chunk = 50_000
    in_tmp = os.path.join(BASE, "_cpu_in.txt")
    out_tmp = os.path.join(BASE, "_cpu_out.txt")
    t_last = time.time()

    while start < n_tot:
        end = min(n_tot, start + chunk)
        sub = pends[start:end]
        with open(in_tmp, "w", encoding="utf-8") as f:
            for k, row in enumerate(sub):
                xy = row["xy"]
                coords = " ".join(f"{int(xy[2*j])},{int(xy[2*j+1])}" for j in range(4))
                f.write(f"{start + k} | {coords}\n")

        # Pass 1: 1,000,000 steps, grid half=1024 (2049x2049), 4 threads
        subprocess.run([SIM_CPU, "check", "1000000", "1024", "4", in_tmp, out_tmp], check=True)

        leftover = []
        with open(out_tmp, "r", encoding="utf-8") as f:
            for k, line in enumerate(f):
                parts = [x.strip() for x in line.split("|")]
                status = parts[1]
                t_ini = int(parts[2])
                if status == "OK":
                    st["cpu_ok"] += 1
                    if t_ini > st["cpu_max_t_start"]:
                        st["cpu_max_t_start"] = t_ini
                    bk = min(255, max(0, t_ini // 1000))
                    st["hist_t_start"][bk] += 1
                else:
                    leftover.append((start + k, sub[k], status))

        # Pass 2: 5,000,000 steps, grid half=2048 (4097x4097), 4 threads
        if leftover:
            in2 = os.path.join(BASE, "_cpu_in2.txt")
            out2 = os.path.join(BASE, "_cpu_out2.txt")
            with open(in2, "w", encoding="utf-8") as f:
                for gid, row, _ in leftover:
                    xy = row["xy"]
                    coords = " ".join(f"{int(xy[2*j])},{int(xy[2*j+1])}" for j in range(4))
                    f.write(f"{gid} | {coords}\n")
            subprocess.run([SIM_CPU, "check", "5000000", "2048", "4", in2, out2], check=True)
            with open(out2, "r", encoding="utf-8") as f:
                for (gid, row, _), line in zip(leftover, f):
                    parts = [x.strip() for x in line.split("|")]
                    status = parts[1]
                    t_ini = int(parts[2])
                    if status == "OK":
                        st["cpu_ok"] += 1
                        if t_ini > st["cpu_max_t_start"]:
                            st["cpu_max_t_start"] = t_ini
                        bk = min(255, max(0, t_ini // 1000))
                        st["hist_t_start"][bk] += 1
                    else:
                        xy = row["xy"]
                        coords = " ".join(f"{int(xy[2*j])},{int(xy[2*j+1])}" for j in range(4))
                        pts = [(int(xy[2*j]), int(xy[2*j+1])) for j in range(4)]
                        log(f"[CANDIDATE WITHOUT HIGHWAY IN 5M] id={gid} status={status} coords={coords}")
                        with open(CANDIDATES_TXT, "a", encoding="utf-8") as fc:
                            fc.write(f"4 | {coords} | status={status}\n")
                        prov = False
                        if _prove_start is not None:
                            try:
                                _prove_start(pts, 120000)
                                prov = True
                            except Exception as e:
                                log(f"    prove.py did not prove it ({e})")
                        st["candidates"].append({"id": int(gid), "coords": coords, "status_5m": status, "proved": prov})
                        if prov:
                            st["proved"].append(coords)
                            log(f"*** PROVED NON-HIGHWAY START WITH 4 SQUARES: {coords} ***")
            for p in (in2, out2):
                if os.path.exists(p):
                    os.remove(p)

        start = end
        st["cpu_processed"] = start
        save_state(st)
        if time.time() - t_last > 120 or start >= n_tot:
            t_last = time.time()
            log(f"[CPU] {start:,}/{n_tot:,} ({100.0*start/n_tot:.1f}%) | ok={st['cpu_ok']:,} | candidates={len(st['candidates'])} | max_t_start_cpu={st['cpu_max_t_start']:,}")

    for p in (in_tmp, out_tmp):
        if os.path.exists(p):
            os.remove(p)

    if st["cpu_processed"] >= n_tot:
        st["phase"] = "done"
        st["done"] = True
        save_state(st)


def write_result(st):
    max_t = max(int(st["max_t_start_gpu"]), int(st["cpu_max_t_start"]))
    total_ok = int(st["gpu_ok"]) + int(st["cpu_ok"])
    all_ok = sums_verified(st)
    res = {
        "search": "Four black squares: do all starts in the family reach the highway?",
        "updated_at": time.strftime("%Y-%m-%d %H:%M:%S"),
        "done": bool(st["done"]),
        "phase": st["phase"],
        "family": {
            "box": "-64 <= x, y <= 64",
            "max_gap": 2100,
            "wait_rule": "at most 2,100 steps after the previous square or after the last wall-building moment, whichever is later: t <= max(tl, lastw) + 2100",
            "tmax": 9000,
            "gpu_highway_criterion": "4 equal periods of 104 turns verified step-by-step, displacement (+-2,+-2) with same heading, diagonal strip width < 16, min_u > M_before(T_trig) and min_u > M_before(T_trig - 312) + 12",
            "cpu_highway_criterion": "6 equal periods of 104 turns, displacement (+-2,+-2) with same heading, diagonal strip width < 12, min_u > M_before(T_gar - 624) + 12",
        },
        "totals": {
            "triples_total": int(st["n_triples_total"]),
            "triples_done": int(st["idx_triple"]),
            "four_square_starts_tested": int(st["children_total"]),
            "highway_guaranteed_gpu": int(st["gpu_ok"]),
            "deferred_to_cpu": int(st["gpu_pend"]),
            "highway_guaranteed_cpu": int(st["cpu_ok"]),
            "highway_guaranteed_total": total_ok,
            "histogram_total": sum(int(v) for v in st["hist_t_start"]),
            "candidates_without_highway": len(st["candidates"]),
            "proved_without_highway": len(st["proved"]),
        },
        "all_reach_the_highway": all_ok,
        "max_highway_start_step": max_t,
        "gpu_time_s": round(float(st["gpu_time_s"]), 2),
        "gpu_steps_total": int(st["steps_total"]),
        "hist_t_start_by_1000": {str(i * 1000): int(v) for i, v in enumerate(st["hist_t_start"]) if v > 0},
        "candidates": st["candidates"],
        "proved": st["proved"],
    }
    tmp = RESULT_JSON + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(res, f, indent=2, ensure_ascii=False)
    safe_replace(tmp, RESULT_JSON)


def main():
    if not os.path.exists(TRIPLES_BIN):
        log("[INIT] Generating triples.bin with gen_triples.exe (4 threads)...")
        subprocess.run([GEN_TRIPLES, TRIPLES_BIN, "4"], check=True)

    triples = np.memmap(TRIPLES_BIN, dtype=DT_TRIPLE, mode="r")
    n_triples = len(triples)
    st = load_state()
    st["n_triples_total"] = int(n_triples)
    sync_pending_file(st)

    if st["done"]:
        write_result(st)
        if sums_verified(st):
            log(f"[DONE] All {EXPECTED_STARTS:,} starts reach the highway (all sums closed).")
        else:
            log(f"[DONE] Finished, but sums did not close or candidates remain: tested={st['children_total']:,}, ok={st['gpu_ok'] + st['cpu_ok']:,}, candidates={len(st['candidates'])}.")
        return

    if st["phase"] == "gpu":
        m = CudaFour(blocks=48, threads=512, pend_cap=2_000_000)
        log(f"[GPU] Starting/resuming at triple {st['idx_triple']:,}/{n_triples:,} | VRAM={m.vram_bytes/1e6:.1f} MB")
        t_last_log = time.time()
        t_sess = time.time()
        children_sess = 0

        def process_chunk(sub_arr):
            r = m.run_triples(sub_arr, MAX_STEPS=200000)
            if r["pend_dropped"] > 0 and len(sub_arr) > 1:
                mid = len(sub_arr) // 2
                process_chunk(sub_arr[:mid])
                process_chunk(sub_arr[mid:])
                return
            assert r["pend_dropped"] == 0, "Unrecoverable pend_cap overflow"
            if len(r["pend"]) > 0:
                with open(PEND_BIN, "ab") as fp:
                    r["pend"].tofile(fp)
            st["children_total"] += int(r["children"])
            st["gpu_ok"] += int(r["ok"])
            st["gpu_pend"] += int(r["pend_tot"])
            st["steps_total"] += int(r["steps"])
            st["gpu_time_s"] += float(r["elapsed_s"])
            if int(r["max_t_start"]) > st["max_t_start_gpu"]:
                st["max_t_start_gpu"] = int(r["max_t_start"])
            for k in range(256):
                st["hist_t_start"][k] += int(r["hist"][k])

        try:
            while st["idx_triple"] < n_triples:
                i0 = st["idx_triple"]
                i1 = min(n_triples, i0 + BATCH_TRIPLES)
                c_before = st["children_total"]
                sub = np.array(triples[i0:i1])
                process_chunk(sub)
                st["idx_triple"] = i1
                children_sess += (st["children_total"] - c_before)
                save_state(st)

                if time.time() - t_last_log >= 180 or i1 >= n_triples:
                    t_last_log = time.time()
                    dt_s = max(0.001, time.time() - t_sess)
                    rate_m = (children_sess / dt_s) / 1e6
                    pct = 100.0 * i1 / n_triples
                    rem = max(0, EXPECTED_STARTS - st["children_total"])
                    eta_h = (rem / max(1.0, children_sess / dt_s)) / 3600.0
                    log(
                        f"[GPU] {i1:,}/{n_triples:,} ({pct:5.2f}%) | {st['children_total']/1e9:.3f}B | "
                        f"ok={st['gpu_ok']:,} pend={st['gpu_pend']:,} | {rate_m:.2f} M/s | "
                        f"max_t_start={st['max_t_start_gpu']:,} | ETA={eta_h:.2f}h"
                    )
                    write_result(st)
        finally:
            m.close()

        if st["idx_triple"] >= n_triples:
            st["phase"] = "cpu"
            save_state(st)
            write_result(st)
            log(f"[GPU] COMPLETE! {st['children_total']:,} starts | ok_gpu={st['gpu_ok']:,} | pending_cpu={st['gpu_pend']:,}")

    if st["phase"] == "cpu":
        run_pending_cpu(st)

    write_result(st)
    if sums_verified(st):
        log(f"[DONE] All {EXPECTED_STARTS:,} starts reach the highway | ok_gpu={st['gpu_ok']:,} | ok_cpu={st['cpu_ok']:,} | max_t_start={max(st['max_t_start_gpu'], st['cpu_max_t_start']):,}")
    else:
        log(f"[INCOMPLETE/CHECK] done={st['done']} | total={st['children_total']:,} | ok_gpu={st['gpu_ok']:,} | ok_cpu={st['cpu_ok']:,} | candidates={len(st['candidates'])}")


if __name__ == "__main__":
    main()

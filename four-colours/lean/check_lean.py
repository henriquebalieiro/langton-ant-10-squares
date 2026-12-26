"""Check the 89 starts of squares.csv in Lean 4.20.0.

Run:  python check_lean.py [how many Lean programs at the same time, default 2]

`lean` must be on the PATH, or give its place in the environment variable LEAN. It compiles FourColourAnt.lean, then runs Controls.lean and
Start01.lean to Start89.lean, looks in each file for the theorems about the start in that line of squares.csv, and allows only Lean's three
usual axioms. Most files need less than 5 GB of memory, the longest about 6. With 2 at a time it takes about half an hour.
"""
import concurrent.futures as cf
import csv
import os
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = os.environ.get("LEAN", "lean")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def lean(*args):
    p = subprocess.run([LEAN, "--trust=0", *args], cwd=HERE, env=dict(os.environ, LEAN_PATH=str(HERE)),
                       capture_output=True, text=True, encoding="utf-8")
    return p.returncode, (p.stdout + p.stderr).strip()


def statements(rule, colour, x, y):
    """The two theorems a file must have, word for word."""
    n = lambda v: f"({v})" if int(v) < 0 else str(v)
    s = f"(start .c{colour} {n(x)} {n(y)})"
    return (f"""theorem unbounded_box (M : Int) :
    (∃ t, (pos .{rule} {s} t).1 ≤ -M) ∧
    (∃ t, M ≤ (pos .{rule} {s} t).1) ∧
    (∃ t, (pos .{rule} {s} t).2 ≤ -M) ∧
    (∃ t, M ≤ (pos .{rule} {s} t).2) :=
""", f"""theorem never_periodic_turns (Q : Nat) (hQ : 0 < Q) :
    ¬ ∃ T, ∀ t, T ≤ t →
      turn .{rule} {s} (t + Q) = turn .{rule} {s} t :=
""")


def check(job):
    i, r = job
    name = f"Start{i:02d}"
    text = (HERE / f"{name}.lean").read_text(encoding="utf-8")
    for st in statements(r["rule"], r["colour"], r["x"], r["y"]):
        if text.count(st) != 1:
            return name, "the theorem about this start is not in the file"
    if (f"theorem numbers : total cert.steps = {r['from_step']} ∧ (word cert.bs 0).length = {r['steps']} ∧ "
            f"growth cert.bs = {r['more']} := by\n") not in text:
        return name, "the numbers are not those of squares.csv"
    code, out = lean(f"{name}.lean")
    if code:
        return name, out[:300]
    found = dict(re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]", out))
    for th in ("numbers", "proved", "unbounded_box", "never_periodic_turns"):
        full = f"{name}.{th}"
        if f"'{full}' does not depend on any axioms" not in out and not (
                full in found and set(re.split(r",\s*", found[full])) <= AXIOMS):
            return name, f"axioms of {th}: {found.get(full)}"
    return name, ""


def main():
    jobs = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    for args in (("-o", "FourColourAnt.olean", "FourColourAnt.lean"), ("Controls.lean",)):
        code, out = lean(*args)
        print(args[-1], "ok" if not code and not out else out, flush=True)
        if code or out:
            sys.exit(1)
    with open(HERE.parent / "squares.csv", encoding="utf-8") as f:
        rows = list(enumerate(csv.DictReader(f), 1))
    good = 0
    with cf.ThreadPoolExecutor(jobs) as pool:
        for name, wrong in pool.map(check, rows):
            good += not wrong
            print(name, wrong or "ok", flush=True)
    print(f"{good} of {len(rows)} starts proved")
    sys.exit(good != len(rows))


if __name__ == "__main__":
    main()

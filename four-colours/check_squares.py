"""A second look at squares.csv that shares nothing with prove_squares.py: it runs every start the plain way.

For each start it lets the ant walk, and at each step where the table says that a new cycle begins it checks that the ant has
just entered a column further east than ever before, and that the last cycle went round a box of the size in the table.

usage: python check_squares.py [steps for each start: 2000000] [processes: all cores]
"""
import csv
import sys
from multiprocessing import Pool
from pathlib import Path

SIDE = 6000


def check(row):
    rule, table = row["rule"], {k: int(v) for k, v in row.items() if k != "rule"}
    floor, home = bytearray(SIDE * SIDE), SIDE * (SIDE // 2) + SIDE // 2
    floor[home + table["x"] + SIDE * table["y"]] = table["colour"]
    ahead, to_right = SIDE, {SIDE: 1, 1: -SIDE, -SIDE: -1, -1: SIDE}  # facing north; what lies to the right of each direction
    ant, step, cycles, begin, record = home, 0, 0, table["from_step"], 0
    west = east = south = north = None
    while begin <= STEPS:
        while step < begin:
            colour = floor[ant]
            floor[ant] = colour + 1 if colour < 3 else 0
            ahead = to_right[ahead] if rule[colour] == "R" else -to_right[ahead]
            ant += ahead
            step += 1
            x, y = ant % SIDE, ant // SIDE
            if step == begin and x <= record:
                return f"{row}: no new column at step {step}"
            if x > record:
                record = x
            if west is not None:
                west, east, south, north = min(west, x), max(east, x), min(south, y), max(north, y)
        if west is not None:
            n = cycles - 1
            box, said = (east - west + 1, north - south + 1), (table["width"] + n * table["grows"], table["height"] + n * table["grows"])
            if box != said:
                return f"{row}: the box of cycle {n} is {box}, the table says {said}"
        west = east = ant % SIDE
        south = north = ant // SIDE
        begin += table["steps"] + table["more"] * cycles
        cycles += 1
    return cycles - 1


def init(steps):
    global STEPS
    STEPS = steps


if __name__ == "__main__":
    steps = int(sys.argv[1]) if len(sys.argv) > 1 else 2_000_000
    with open(Path(__file__).with_name("squares.csv"), encoding="utf-8") as f:
        rows = list(csv.DictReader(f))
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else None, initializer=init, initargs=(steps,)) as pool:
        results = pool.map(check, rows, chunksize=1)
    wrong = [r for r in results if isinstance(r, str)]
    print(*wrong, sep="\n", end="\n" if wrong else "")
    print(f"{len(rows)} starts, {steps} steps each: {sum(r for r in results if not isinstance(r, str))} cycles as in the table, {len(wrong)} starts not as in the table")
    sys.exit(bool(wrong))

"""Four-colour ants that draw a growing square for ever, from one painted cell. This program proves it.

Rule word over {R, L}: on a cell of colour c the ant turns by letter c, the colour becomes c + 1 (mod 4), and the ant moves
one cell. It starts at (0, 0) facing north. The floor has colour 0, except for one painted cell.

usage: python prove_squares.py                       proves every start in squares.csv (about a minute on eight cores)
       python prove_squares.py LRRR 2 1 -2           one start: rule, colour, x, y

Why a finite check is enough (README.md says it at more length). Let X be the picture when the ant enters a new eastern
column, and follow the run until it has done so h more times. Take two vertical lines, d columns apart, that the run crosses
at the same rows, in the same directions and in the same order, and two such horizontal lines. Repeat the strips between the
lines n more times: the run repeats its walk in every copy and changes nowhere else. If the picture at the end of the run is
the picture at its start with each strip once more, the same happens again, one step larger, and so on for ever.
"""
import csv
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

DX, DY = (0, 1, 0, -1), (1, 0, -1, 0)  # north, east, south, west


def walk(rule, grid, x, y, face, stop):
    """Runs the ant on `grid`, changing it, until stop(x, steps). Returns the path, with both ends, and the last direction."""
    turn, path = [1 if letter == "R" else 3 for letter in rule], [(x, y)]
    while True:
        colour = grid.get((x, y), 0)
        face = (face + turn[colour]) % 4
        grid[x, y] = (colour + 1) % len(rule)
        x, y = x + DX[face], y + DY[face]
        path.append((x, y))
        if stop(x, len(path) - 1):
            return path, face


def crossings(path, axis):
    """For each line k | k + 1 across the axis (0: x, 1: y): where the path crosses it and which way, in order."""
    lines = {}
    for p, q in zip(path, path[1:]):
        if p[axis] != q[axis]:
            lines.setdefault(min(p[axis], q[axis]), []).append((p[1 - axis], q[axis] > p[axis]))
    return lines


def repeat(k, a, d, n):
    """The strip a < k <= a + d is there n more times. Returns the coordinate that k had before."""
    return k if k <= a + d else k - n * d if k > a + (n + 1) * d else a + 1 + (k - a - 1) % d


def doubled(word, place):
    """word: the order in which a run crosses the left (l) and the right (r) line of a strip. Returns that order for the two
    outer lines when the strip is there twice. The places are 0 | 1 | 2 | 3, and the copies are 1 and 2."""
    todo, outer = {1: list(word), 2: list(word)}, ""
    while True:
        step = (-1 if todo[place].pop(0) == "l" else 1) if place in todo else 1 if place == 0 else -1
        new = place + step
        if new in todo:
            if not todo[new]:
                return outer
            assert todo[new].pop(0) == ("l" if step == 1 else "r")
        outer += "l" if 0 in (place, new) else "r" if 3 in (place, new) else ""
        place = new


def certificate(X, face0, path, Y, face1, d):
    """X, face0: picture and direction at the start of the run. path, Y, face1: the run and its end. None if a check fails."""
    p0, p1, read = path[0], path[-1], set(path[:-1])
    low, high = ([f(p[i] for p in path) for i in (0, 1)] for f in (min, max))
    # the run reads no cell that is `depth` or more away from every side of its box: call that middle part the dead zone
    depth = 1 + max(min(p[0] - low[0], high[0] - p[0], p[1] - low[1], high[1] - p[1]) for p in read)
    dead = [(low[i] + depth, high[i] - depth) for i in (0, 1)]
    if face1 != face0 or max(abs(p1[1] - p0[1]), abs(p1[0] - p0[0])) > d:
        return None

    # 1. in each direction, two lines d apart, both through the dead zone, that the run crosses in the same way
    lines, cut = [crossings(path, i) for i in (0, 1)], []
    for i in (0, 1):
        found = [a for a in range(dead[i][0] + d, dead[i][1] - 3 * d) if a in lines[i] and lines[i][a] == lines[i].get(a + d)]
        if not found:
            return None
        cut.append(min(found, key=lambda a: abs(2 * a - low[i] - high[i])))
    in_strip = [lambda k, a=a: a < k <= a + d for a in cut]

    # 2. the run neither starts nor ends in a strip, and no strip is entered inside the other one
    if any(in_strip[i](p[i]) for i in (0, 1) for p in (p0, p1)):
        return None
    if any(in_strip[1 - i](place) for i in (0, 1) for place, _ in lines[i][cut[i]]):
        return None

    # 3. with the vertical strip there twice, its outer lines are crossed in the same order as before,
    #    so the horizontal lines still see the same crossings in the same order
    word = "".join({cut[0]: "l", cut[0] + d: "r"}.get(min(p[0], q[0]), "") for p, q in zip(path, path[1:]) if p[0] != q[0])
    if doubled(word, 3 if p0[0] > cut[0] else 0) != word:
        return None

    # 4. the end picture is the start picture with each strip once more, moved by `shift`, except perhaps in the dead zone
    shift = [p1[i] - p0[i] - d * (p0[i] > cut[i]) for i in (0, 1)]
    if not all(-d <= s <= 0 for s in shift):
        return None
    cells = [k for grid in (X, Y) for k in grid]
    xs, ys = (range(min(k[i] for k in cells), max(k[i] for k in cells) + d + 1) for i in (0, 1))
    for x in xs:
        for y in ys:
            if not (dead[0][0] <= x <= dead[0][1] + d and dead[1][0] <= y <= dead[1][1] + d):
                if Y.get((x + shift[0], y + shift[1]), 0) != X.get((repeat(x, cut[0], d, 1), repeat(y, cut[1], d, 1)), 0):
                    return None
    return {
        "steps": len(path) - 1,
        "more": sum(in_strip[0](x) or in_strip[1](y) for x, y in path[:-1]),
        "width": high[0] - low[0] + 1, "height": high[1] - low[1] + 1, "grows": d,
        "depth": depth, "cut": tuple(cut), "shift": tuple(shift),
    }


def prove(start, limit=1_000_000):
    """start: rule, colour, x, y. Returns the first step from which the proof works, and the proof data."""
    rule, colour, px, py = start
    h, d = {"LRRR": (1, 2), "RLRR": (2, 4)}[rule]  # new columns per cycle, and how much the square grows
    grid, place, face, t, east, laps = {(px, py): colour}, (0, 0), 0, 0, 0, []
    while t < limit:
        path, face = walk(rule, grid, *place, face, lambda x, steps: x > east or t + steps >= limit)
        place, t, east = path[-1], t + len(path) - 1, max(east, path[-1][0])
        laps = laps[-h:] + [(dict(grid), face, t, path)]
        if len(laps) > h and east >= 6 * d:
            X, face0, t0, before = laps[0]
            run = before[-1:] + [p for lap in laps[1:] for p in lap[3][1:]]
            if proof := certificate(X, face0, run, grid, face, d):
                return t0, proof
    return None


def report(start):
    if found := prove(start):
        t, p = found
        return True, f"PROVED {start}: from step {t} on, cycle n = 0, 1, 2, ... takes {p['steps']} + {p['more']} n steps and goes round a box of {p['width']} + {p['grows']} n by {p['height']} + {p['grows']} n cells"
    return False, f"NOT PROVED {start}"


if __name__ == "__main__":
    if len(sys.argv) == 5:
        starts = [(sys.argv[1], *map(int, sys.argv[2:]))]
    else:
        with open(Path(__file__).with_name("squares.csv"), encoding="utf-8") as f:
            starts = [(r["rule"], int(r["colour"]), int(r["x"]), int(r["y"])) for r in csv.DictReader(f)]
    with ProcessPoolExecutor(max_workers=int(sys.argv[1]) if len(sys.argv) == 2 else None) as pool:
        results = list(pool.map(report, starts))
    print(*(line for _, line in results), sep="\n")
    print(f"{sum(ok for ok, _ in results)} of {len(results)} proved")
    sys.exit(not all(ok for ok, _ in results))

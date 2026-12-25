"""
Langton's ant without a highway: a finite check that proves "forever".
Written by Clau (Claude, an AI made by Anthropic), 25 December 2026. No libraries.
Use: python3 prove.py "x,y x,y ..."

RULE. Infinite white board with a few black squares. The ant starts at (0,0) facing north; x to the east, y to the north.
White: turn right. Black: turn left. Flip the square, then move one step.

IDEA. From some step T0 on, the turns split into "laps" Q0, Q1, Q2, ... with
      Qm = V^(a1+k1 m) W1 V^(a2+k2 m) W2 ... V^(an+kn m) Wn
V is a fixed block of 32 turns that carries the ant 4 squares along a wall. The Wi are the joints.

Let f be the fold that pulls everything outside a central band 4 squares inwards (in x and in y).
Call "label" each letter of each Wi, and each letter of V inside each stretch i.
Em(e) = the squares visited by label e in lap m. Bm = the board at the start of lap m.

WE CHECK (all of it finite, integers only):
 (1) walking from the start, at step T0 the ant reads Q0 and then Q1, and faces the same way after each;
 (2) the sum of ki*(displacement of V in stretch i) is zero, so the starting point moves by the same amount every lap
     and the ends of Em(e) are linear functions of m;
 (3) E1(e) = f^-1(E0(e)) for every label e. Each end moves by -4, 0 or +4 per lap, and moves outwards only when it is
     already on the outer side, so the same case applies in every lap: E(m+1)(e) = f^-1(Em(e)) for all m;
 (4) D = the squares z with B1(z) != B0(f(z)). D is finite. No f^k(z), k>=1, z in D, is a square visited in Q0.

WHY IT IS ENOUGH. A label visits each square at most once, and the order of the labels at a square is the same in every lap.
By (3), z receives in lap m+1 the same labels, in the same order, as f(z) in lap m. So the number of flips of z in lap m+1
equals that of f(z) in lap m, and therefore
      { z : B(m+2)(z) != B(m+1)(f(z)) }  =  { z : B(m+1)(z) != Bm(f(z)) }  =  ...  =  D.
If z is visited in lap m+1, then f^(m+1)(z) is visited in Q0; by (4) z is not in D; so z has the colour that f(z) had,
and the ant reads the same label. By induction the ant reads Qm for every m.
 (5) k1 >= 1 and W1 does not continue V. If the turns became periodic with period P, a stretch V^(a1+k1 m) longer than
     P+32 would force everything after it to repeat every 32 turns, and W1 would continue V. So there is no period at all;
     the highway (period 104) never comes.

The folding argument is due to Benjamin Gundersen, its form with double laps to offroad-ant.
"""
import sys

V = tuple(1 if c == 'L' else 0 for c in 'RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR')  # L left (black), R right (white)
STEP = ((0, 1), (1, 0), (0, -1), (-1, 0))  # north, east, south, west


class Failed(Exception):
    pass


def require(ok, why):
    if not ok:
        raise Failed(why)


class Ant:
    def __init__(self, black):
        self.board = set(black)
        require(len(self.board) == len(black), 'repeated square')
        self.x = self.y = self.d = self.t = 0

    def walk(self, n):
        turns = []
        for _ in range(n):
            z = (self.x, self.y)
            black = z in self.board
            turns.append(1 if black else 0)
            if black:
                self.board.remove(z)
                self.d = (self.d - 1) % 4
            else:
                self.board.add(z)
                self.d = (self.d + 1) % 4
            self.x += STEP[self.d][0]
            self.y += STEP[self.d][1]
        self.t += n
        return turns

    def pose(self):
        return self.x, self.y, self.d


def follow(turns, pose):
    """squares visited by a list of turns, without looking at colours"""
    x, y, d = pose
    squares = []
    for g in turns:
        squares.append((x, y))
        d = (d - 1) % 4 if g else (d + 1) % 4
        x += STEP[d][0]
        y += STEP[d][1]
    return squares, (x, y, d)


# ------------------------------------------------------- find the laps (only a suggestion; the decision is made by check())
def suggest(turns):
    n = len(turns)
    s = bytes(turns)
    v = bytes(V)
    runs = []  # (position, copies of V)
    i = s.find(v)
    while i >= 0:
        c = 1
        while s.startswith(v, i + 32 * c):
            c += 1
        runs.append((i, c))
        i = s.find(v, i + 32 * c)
    runs = runs[:-2]
    joint = [s[runs[j][0] + 32 * runs[j][1]:runs[j + 1][0]] for j in range(len(runs) - 1)]
    runs = runs[:-1]
    for per in range(2, 41):
        if len(runs) < 4 * per:
            break
        z = len(runs)
        grow = [runs[z - per + j][1] - runs[z - 2 * per + j][1] for j in range(per)]
        if min(grow) < 0 or sum(grow) == 0:
            continue
        j = z - per - 1  # go back while the pattern holds
        while j >= 0 and joint[j] == joint[j + per] and runs[j + per][1] - runs[j][1] == grow[(j - (z - per)) % per]:
            j -= 1
        first = j + 1
        if z - first < 3 * per:
            continue
        for k in range(first, z - 2 * per):  # the first lap may still be crooked: try the next ones
            if grow[(k - (z - per)) % per] >= 1:
                yield runs[k][0], [(runs[k + q][1], grow[(k + q - (z - per)) % per], tuple(joint[k + q])) for q in range(per)]


def word(blocks, m):
    w = []
    for a, k, joint in blocks:
        w += list(V) * (a + k * m) + list(joint)
    return w


# ------------------------------------------------------- the check
def fold1(v, band):
    return v + 4 if v < band[0] else v - 4 if v >= band[1] else v


def labels(blocks, m, pose):
    """for each label, the list of squares it visits in lap m, in order"""
    out = []
    for a, k, joint in blocks:
        copies = a + k * m
        require(copies >= 1, 'a stretch without any copy of V')
        one, end = follow(V, pose)
        dx, dy = end[0] - pose[0], end[1] - pose[1]
        require(end[2] == pose[2] and sorted((abs(dx), abs(dy))) == [0, 4], 'V must move 4 squares in a straight line')
        for x, y in one:
            out.append([(x + dx * c, y + dy * c) for c in range(copies)])
        pose = (pose[0] + dx * copies, pose[1] + dy * copies, pose[2])
        squares, pose = follow(joint, pose)
        out += [[z] for z in squares]
    return out, pose


def find_band(E0, E1, axis):
    """a band [lo,hi) for which the preimage of each progression of E0 is that of E1, on this axis"""
    pairs = set()
    for a, b in zip(E0, E1):
        pairs.add((min(z[axis] for z in a), max(z[axis] for z in a), min(z[axis] for z in b), max(z[axis] for z in b)))
    every = [q for p in pairs for q in p]
    for lo in range(min(every), max(every) + 1):
        for hi in range(max(every) + 1, lo + 3, -1):
            for u, v, uu, vv in pairs:
                pre = [w for w in range(u - 4, v + 5, 4) if u <= fold1(w, (lo, hi)) <= v]  # preimage, point by point
                if pre[0] != uu or pre[-1] != vv:
                    break
            else:
                return lo, hi
    raise Failed('no band works')


def check(black, T0, blocks):
    Q0, Q1 = word(blocks, 0), word(blocks, 1)
    f = Ant(black)
    f.walk(T0)
    p0, B0 = f.pose(), set(f.board)
    require(f.walk(len(Q0)) == Q0, 'did not read Q0')
    p1, B1 = f.pose(), set(f.board)
    require(f.walk(len(Q1)) == Q1, 'did not read Q1')
    require(p0[2] == p1[2] == f.pose()[2], 'the direction must return')                                 # (1)
    sx = sy = 0
    pose = p0
    for a, k, joint in blocks:
        _, end = follow(V, pose)
        dx, dy = end[0] - pose[0], end[1] - pose[1]
        sx += k * dx
        sy += k * dy
        _, pose = follow(joint, (pose[0] + dx * a, pose[1] + dy * a, pose[2]))
    require((sx, sy) == (0, 0), 'the starting point does not move by a fixed amount')                   # (2)
    E0, end0 = labels(blocks, 0, p0)
    E1, end1 = labels(blocks, 1, p1)
    require(end0 == p1 and end1 == f.pose(), 'the geometry does not match the walk')
    fx, fy = find_band(E0, E1, 0), find_band(E0, E1, 1)

    def fold(z):
        return fold1(z[0], fx), fold1(z[1], fy)

    def unfold(squares):
        return {(x + i, y + j) for x, y in squares for i in (-4, 0, 4) for j in (-4, 0, 4) if fold((x + i, y + j)) == (x, y)}

    for a, b in zip(E0, E1):                                                                            # (3)
        require(len(set(a)) == len(a) and len(set(b)) == len(b), 'a label visits a square twice')
        require(unfold(a) == set(b), 'E1 is not the preimage of E0')
        for axis, band in ((0, fx), (1, fy)):
            u0, u1 = min(z[axis] for z in a), min(z[axis] for z in b)
            v0, v1 = max(z[axis] for z in a), max(z[axis] for z in b)
            first = band[0] + (u0 - band[0]) % 4             # smallest fixed point of the same class mod 4
            last = band[1] - 1 - (band[1] - 1 - u0) % 4      # largest fixed point
            for q0, q1 in ((u0, u1), (v0, v1)):
                require(q1 - q0 in (-4, 0, 4), 'an end moved by another amount')
                require(q1 - q0 != -4 or q0 <= first, 'an end moved inwards')
                require(q1 - q0 != 4 or q0 >= last, 'an end moved inwards')
    visited0 = {z for a in E0 for z in a}
    D = B1 ^ unfold(B0)                                                                                 # (4)
    for z in D:
        seen = set()
        w = fold(z)
        while w not in seen:
            require(w not in visited0, 'a leftover square touches the path')
            seen.add(w)
            w = fold(w)
    a1, k1, W1 = blocks[0]
    require(k1 >= 1 and all(k >= 0 for _, k, _ in blocks), 'the first stretch must grow')
    require(any(g != V[i % 32] for i, g in enumerate(W1)), 'W1 only continues V')                       # (5)
    return {'black squares': len(black), 'T0': T0, 'steps in lap 0': len(Q0), 'more steps per lap': len(Q1) - len(Q0),
            'more black squares per lap': len(B1) - len(B0), 'shift per lap': (p1[0] - p0[0], p1[1] - p0[1]),
            'blocks (copies, growth, joint length)': [(a, k, len(w)) for a, k, w in blocks], 'labels': len(E0),
            'squares visited in Q0': len(visited0), 'leftover squares': len(D), 'bands': (fx, fy)}


def highway(black, n=120000):
    g = Ant(black).walk(n)
    i = n - 1
    while i >= 104 and g[i] == g[i - 104]:
        i -= 1
    return i - 103 if n - i > 3000 else None


def prove(black, steps=60000):
    g = Ant(black).walk(steps)
    error = 'no regular lap found'
    for T0, blocks in suggest(g):
        try:
            return check(black, T0, blocks)
        except Failed as e:
            error = str(e)
    raise Failed(error)


if __name__ == '__main__':
    for arg in sys.argv[1:]:
        black = [tuple(int(v) for v in q.split(',')) for q in arg.split()]
        print(len(black), 'black squares:', ' '.join('(%d,%d)' % c for c in black))
        try:
            r = prove(black)
            print('  PROVED: the highway never comes.')
            for k, v in r.items():
                print('   ', k + ':', v)
        except Failed as e:
            h = highway(black)
            print('  no proof (%s).' % e, 'Highway from step %d on.' % h if h is not None else 'No highway seen.')

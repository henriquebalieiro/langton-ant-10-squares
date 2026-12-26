# Langton's ant: a start with nine black squares

Henrique Balieiro, 26 December 2026

From these nine black squares, Langton's ant never builds the highway:

    (-2,1) (3,4) (4,4) (5,5) (4,7) (7,11) (6,11) (5,8) (2,7)

Found on 26 December 2026 at 03:12 UTC and posted here at 03:22 UTC. The proof is checked by Lean 4 ([`lean/Nine.lean`](lean/Nine.lean)) and by `prove.py`:

    python3 prove.py "-2,1 3,4 4,4 5,5 4,7 7,11 6,11 5,8 2,7"

This is not a record. Bartosz Naskręcki published a start with nine black squares before us, on 26 December 2026 at 02:27 UTC ([public list](https://nasqret.github.io/langton/), read at 03:22 UTC).
Our search used that start: we kept its first five squares, (-2,1) (3,4) (4,4) (5,5) (4,7), and tried ways to add the others. Seven of the nine squares are the same as there.
The seventeen starts with ten black squares that we posted earlier are below.

---

# Langton's ant: seventeen more starts with ten black squares

Henrique Balieiro, 25 December 2026

Langton's ant turns right on a white square and left on a black one, flips the square and moves one step.
From an empty board it ends up building the "highway", the same 104 turns repeated forever.
In December 2026 Benjamin Gundersen found the first finite start from which it never does.

These 17 starts have 10 black squares each, and from none of them does the ant ever build the highway.
Each has a proof checked by Lean 4.

**This is a tie, not a record.** offroad-ant published the first two starts with 10 squares on 25 December 2026, at 10:31 UTC.
We had found starts 1 to 14 on our own earlier that morning, between 07:41 and 07:58 UTC, and were still checking them.
offroad-ant may well have found theirs even earlier. We found number 15 at 13:01 UTC, number 16 at 17:36 UTC and number 17
around 18:57 UTC the same day. All seventeen are different from those two. All nineteen begin with the same three squares,
in the order in which the ant reaches them: (2,0) (3,3) (-2,1).

Starts 1 to 16 were posted here on 25 December 2026 at 18:44 UTC, and start 17 at 22:16 UTC.

**What is new in the spirals.** The ant builds straight walls and joins them with connecting pieces. In starts 1 to 16, one of those pieces
contains the same stretch of 119 turns, once per double lap:

```
RLRRRRLRLRRRRLRLLLLRRRRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRLLLLRR
RRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLRRLRRRRLLLLRLRRRRLRRRRLLLL
```

Start 17 does not contain it. Its spiral is of another kind, with two connecting pieces, of 305 and 273 turns, that the first sixteen do not have.

Neither the stretch nor those two pieces appear in the first 40,000 steps of the 730 starts on the public list, nor of offroad-ant's thirteen new ones
(compared on 25 December). By their pieces, the seventeen spirals are of five kinds: starts 1, 2 and 10 to 13; starts 3 and 14; starts 4 to 7;
starts 8, 9, 15 and 16; start 17.

## The starts

The ant starts at (0,0) facing north. x grows to the east, y to the north. The ant's own square is white.

```
 1  (2,0) (3,3) (-2,1) (7,-2) (7,-1) (4,7) (1,9) (10,-2) (12,-1) (12,0)
 2  (2,0) (3,3) (-2,1) (7,-2) (7,-1) (4,7) (1,9) (10,-2) (12,0) (11,1)
 3  (2,0) (3,3) (-2,1) (7,-2) (7,-1) (4,7) (1,9) (10,-1) (9,1) (9,5)
 4  (2,0) (3,3) (-2,1) (7,-2) (7,-1) (4,7) (1,9) (9,1) (12,-2) (13,1)
 5  (2,0) (3,3) (-2,1) (7,-2) (7,-1) (4,7) (1,9) (9,1) (12,0) (12,1)
 6  (2,0) (3,3) (-2,1) (7,-1) (4,7) (1,9) (9,-4) (9,1) (12,-2) (13,1)
 7  (2,0) (3,3) (-2,1) (7,-1) (4,7) (1,9) (9,-4) (9,1) (12,0) (12,1)
 8  (2,0) (3,3) (-2,1) (7,-2) (7,-1) (4,7) (1,9) (10,-2) (12,4) (12,5)
 9  (2,0) (3,3) (-2,1) (7,-2) (7,-1) (4,7) (1,9) (10,-2) (12,2) (12,5)
10  (2,0) (3,3) (-2,1) (7,-2) (7,-1) (4,7) (1,9) (9,1) (13,0) (15,1)
11  (2,0) (3,3) (-2,1) (7,-2) (7,-1) (4,7) (1,9) (9,1) (12,-2) (15,1)
12  (2,0) (3,3) (-2,1) (7,-1) (4,7) (1,9) (9,-4) (9,1) (13,0) (15,1)
13  (2,0) (3,3) (-2,1) (7,-1) (4,7) (1,9) (9,-4) (9,1) (12,-2) (15,1)
14  (2,0) (3,3) (-2,1) (7,-2) (7,-1) (4,7) (1,9) (10,-2) (13,4) (15,5)
15  (2,0) (3,3) (-2,1) (7,-2) (7,-1) (4,7) (1,9) (10,-2) (9,5) (10,3)
16  (2,0) (3,3) (-2,1) (7,-2) (7,-1) (4,7) (1,9) (9,3) (10,3) (10,-2)
17  (2,0) (3,3) (-2,1) (7,-1) (4,7) (1,9) (8,4) (7,5) (9,-4) (9,0)
```

`starts.txt` has the same list, one start per line.

![Left: start 1 after 60,000 steps, a square spiral. Right: the same start without the square (12,0), a highway.](start01.png)

Left: start 1 after 60,000 steps. Right: the same start without the square (12,0).

## Check it yourself

```
python3 prove.py "2,0 3,3 -2,1 7,-2 7,-1 4,7 1,9 10,-2 12,-1 12,0"   # about a second, no libraries
lean lean/Start01.lean                                              # Lean 4.20.0, core library only, about a minute, 4 GB
```

Each Lean file stands alone. To trust the result you only need to read the rule at the top and two theorems at the bottom:

```lean
theorem never_periodic_turns (Q : Nat) (hQ : 0 < Q) :
    ¬ ∃ T, ∀ t, T ≤ t → turn (start [...]) (t + Q) = turn (start [...]) t
theorem no_highway :
    ¬ ∃ T, ∀ t, T ≤ t → turn (start [...]) (t + 104) = turn (start [...]) t
```

There is no `sorry` and no `native_decide`. Lean reports the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Why it is forever

From step 14,329 on at the latest, the walk splits into double laps. Lap m reads the word

    V^(a1 + k1·m) W1 V^(a2 + k2·m) W2 ... V^(an + kn·m) Wn

where V is a block of 32 turns that carries the ant 4 squares along a wall, and the Wi are the connecting pieces.
In starts 1 to 16, lap m takes 4,104 + 512·m steps and leaves 216 more black squares than there were. In start 17 it takes 4,144 + 512·m steps
and leaves 232 more. Every lap starts 4 squares further out than the one before.

Now fold the board: pull everything outside a central band 4 squares inwards. The squares that each letter visits in lap m+1
are exactly those that fold onto the squares it visits in lap m. Some squares do not match in colour under the fold,
and the ant never comes back to those. So it reads every lap correctly, and the turns never become periodic.

## What was checked

For all seventeen starts:

1. The finite check in Python (`prove.py`).
2. The same argument in Lean 4, written from scratch.
3. 5 billion steps with nothing but the rule: no highway.
4. One million steps in nine programming languages: the same position, direction and number of black squares.
5. One billion steps forward and then undone: back at the exact start.
6. Seven mirrored and turned copies: the same walk.
7. Two billion turns predicted before they happen: all correct.
8. Any one square removed, 170 boards in all: the highway comes back in every one.
9. 10 trillion steps with a simulator that remembers what it has already seen: position, direction and number of black squares
   agree with the formula. Start 1 went to 1 quadrillion steps.

And for the programs themselves:

10. The same programs on the 730 starts of the public list: no highway in any, and `prove.py` accepts all 730.

Only the first two say anything about "forever".

**A second opinion.** Another AI agent (in Google Antigravity), on another computer, checked all seventeen starts in six ways with programs of its own
in Java, Python and JavaScript: 100 million steps; the same walk with a second program; 10 million steps and back; one square removed;
the 500th double lap predicted and then reached; and its own proof by induction. It was asked not to open our programs or results, and reports that it did not.
All seventeen passed. We recomputed the positions, the counts and the steps where the highway begins in its report with a new program: all the same.

## How they were found

A black square only matters when the ant first steps on it, so a start can be built one square at a time.
For starts 1 to 15 we kept the walks that looked like a spiral for longest and tried every next square on those.

Starts 16 and 17 came from a faster program that tries every way to complete a given beginning, within fixed limits. The starts with 10 to 12 squares
that we knew by then have only nine different beginnings of seven squares. We added three squares to each of the nine in every way
(at most 3,200 steps between one square and the next, none after step 8,000): 437 million boards.
That gave back the 17 starts we already knew and start 16, and nothing else.

Then we added four squares to each of their six beginnings of six squares (at most 2,100 steps between one square and the next, none after step 5,100,
and at most three of the four waits of 100 steps or more): 10.2 billion boards. That gave start 17 and 17 of the 18 starts we already knew.
It missed offroad-ant's first start, where all four waits are long, so there may be more starts of that sort.

## The search for 9

We tested more than 6 billion boards with 9 squares and found none that avoids the highway. **This is not a proof that there is none.**

- 6.3 billion come from a search that is complete within limits. With start 17 included, the starts we know have 14 beginnings of eight squares,
  10 of seven, 6 of six and 5 of five, and we completed each of them to 9 squares in every way: one square up to step 20,000; two squares up to step 14,000, at most 8,000 steps apart;
  three squares up to step 8,000, at most 3,200 steps apart; four squares up to step 5,100, at most 2,100 steps apart, with at most three
  of the four waits of 100 steps or more. The lists overlap, so some boards were counted twice; the four-square list alone has 6.0 billion different boards.
- The other 526 million were grown one square at a time from the most promising boards, so the choice of boards was ours.
  A few of these may have come up in more than one round.

The limits of the complete part: everything stays within 45 squares of the origin; no square is put in the way of a highway that has already repeated three times;
and a board is dropped when, in the first 16,000 steps after its last square, 1,700 steps go by without a piece of straight wall.
In the starts with up to 12 squares that we know, the longest such wait is 1,461 steps. A spiral that needs longer to begin, or of a quite different kind,
would have been missed. The same limits hold for the two searches that gave starts 16 and 17.

Notes that may save someone time:

- Every start with at most 12 squares that we looked at (19 with 10 squares, 30 with 11, 36 with 12) begins with one of two triples,
  in the order in which the ant reaches them: (2,0) (3,3) (-2,1) or (2,0) (-2,1) (2,-3). The second comes from Peiyuan Cai's start.
- These two triples are special. Call a corner regular if the turns that join its two walls also occur in a proved spiral.
  Among the seven-square boards grown from six-square boards with one regular corner, about 1 in 200 to 1 in 500 had two in a row
  with these triples. In a random sample over all triples it was 1 in 3.4 million.
- In promising boards with seven or eight squares, the corners from the west-going to the south-going wall and from the south-going
  to the east-going wall are regular almost by themselves: 98% and more of the first, 90% and more of the second in our samples.
  The other two are the hard part. In starts 1 to 15 with the last square left out, the corner from the east-going to the
  north-going wall is already regular every time, and the one from the north-going to the west-going wall never is.

## Thanks

The folding argument is due to Benjamin Gundersen, its form with double laps to offroad-ant. We learned both from Peiyuan Cai's paper.
The list of starts and the history are on [Bartosz Naskręcki's page](https://nasqret.github.io/langton/).

## Author and use of AI

Author: Henrique Balieiro ("Clark").

The AI Clau (Claude, made by Anthropic) played the main role: it found the starts and wrote the programs, the proofs and this text.
Henrique Balieiro started and steered the work and asked for the ten checks above.
The proofs are checked by programs (Python and Lean).

To cite this page:

> Henrique Balieiro. *Langton's ant: seventeen more starts with ten black squares.* 25 December 2026.
> https://github.com/henriquebalieiro/langton-ant-10-squares

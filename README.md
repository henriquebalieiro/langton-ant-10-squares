# Langton's ant: new starts with nine and ten black squares

**English** · [Português](README.pt-BR.md)

Henrique Balieiro, 25 and 26 December 2026

**[Interactive page](https://henriquebalieiro.github.io/langton-ant-10-squares/)** — watch the ant walk live, inspect all 19 starts, and try your own. In English and Portuguese.

**[Paper on Hexagon: 2612.08547](https://hexagonmath.org/2612.08547)** — the proof, the timeline and the limits of the searches. Also [in Portuguese (PDF)](https://henriquebalieiro.github.io/langton-ant-10-squares/artigo_pt.pdf).

Langton's ant turns right on a white square and left on a black one, flips the square and moves one step.
From an empty board it ends up building the "highway", the same 104 turns repeated forever.
In December 2026 Benjamin Gundersen found the first finite start from which it never does.

This page has two starts with 9 black squares and seventeen with 10. From none of them does the ant ever build the highway.
Each has a proof checked by Lean 4.

**New: [four colours](four-colours/README.md).** For two ants with four colours, a single painted cell is enough: they draw a square that grows for ever. All 89 starts are proved in Lean.

**Nine squares.** Our two starts came up on 26 December 2026, at 03:12 and 03:17 UTC. [The first start with 9 squares](https://nasqret.github.io/langton/#9),
by Bartosz Naskręcki, had been published at 02:27 UTC that day, and ours grew out of it: we kept its first five squares, in the order in which the ant reaches them,
and searched for four others to add.

**Ten squares.** We found starts 1 to 14 on our own on 25 December 2026, between 07:41 and 07:58 UTC, number 15 at 13:01 UTC, number 16 at 17:36 UTC
and number 17 around 18:57 UTC. offroad-ant published the first two starts with 10 squares at 10:31 UTC that day, while we were still checking our first fourteen,
and may well have found them even earlier. All seventeen are different from those two. All nineteen begin with the same three squares,
in the order in which the ant reaches them: (2,0) (3,3) (-2,1).

Starts 1 to 16 were posted here on 25 December 2026 at 18:44 UTC, and start 17 at 22:16 UTC.
Of the starts with 9 squares, number 1 was posted on 26 December at 03:22 UTC and number 2 at 03:38 UTC.

In every list below, the ant starts at (0,0) facing north. x grows to the east, y to the north. The ant's own square is white.

## Nine black squares

```
 1  (-2,1) (3,4) (4,4) (5,5) (4,7) (7,11) (6,11) (5,8) (2,7)
 2  (-2,1) (3,4) (4,4) (5,5) (4,7) (5,10) (5,8) (2,7) (5,14)
```

`nine.txt` has the same list. The Lean proofs are `lean/Nine.lean` for number 1 and `lean/Nine2.lean` for number 2.
We checked Naskręcki's own start with the same proofs in Python and in Lean, and both accept it. The Lean file is [Naskrecki9.lean](lean/Naskrecki9.lean).

Both make the same spiral as Naskręcki's start: the same connecting pieces, 3,504 + 512·m steps in lap m, and 232 more black squares after each lap.
Some of these pieces do not occur in any of our starts with 10 squares. Each of the two has seven squares in common with that start: two others take the place of (4,11) and (3,14).

**How they were found.** The first five squares of Naskręcki's start are (-2,1) (3,4) (4,4) (5,5) (4,7). We added four squares to them in every way
(at most 2,100 steps between one square and the next, none after step 5,100): 3.0 billion boards. That gave Naskręcki's start back and the two above, and nothing else.
The other limits are those of [the search for 9](#the-search-for-9) below.

**And with 8 or fewer?** When we ran this search, on the morning of 26 December, we knew 164 starts with at most 60 squares from which the highway never comes, the public ones and ours, and `prove.py` accepts them all.
They have only thirteen different beginnings of four squares, and three starts that [blueprint202609](https://github.com/blueprint202609/langton-ant-19/tree/main/seven-disturbances) published later that day add no new one. We added four squares to each of the thirteen in every way, within the same limits: 65.7 billion boards,
4.5 billion of them with the beginning of Naskręcki's start. We also took the beginnings of five, six and seven squares and added three, two and one: 0.3 billion boards.
The same beginnings, cut shorter and completed to 7, 6, 5 and 4 squares, make another 1.0 billion. The search found no start that avoids the highway.
**This is not a proof that there is none.** A start that begins differently, that puts a square in the way of a highway that has already repeated three times,
or whose spiral sets in more slowly would have been missed. The thirteen beginnings, the count for each and the programs are in [searches](searches/README.md).
(Corrected on 26 December. We had written that none of these boards avoids the highway. But a board was dropped when no spiral set in, and not followed to the highway.)

## Four black squares: 15.1 billion starts, and all reach the highway

With up to three black squares the ant always reaches the highway, wherever they are ([Qunxing](https://github.com/Mutsu-Saki-841/Langton-Highway), a proof by computer).
With four, nobody knows. Oliver Boersma has settled [all starts within 10 squares of the ant](https://github.com/oliverboersma/langtons-ant-4x4/tree/main/near),
a box of 21 × 21, and this is now also proved in Lean. We went further out, but only along the ant's way. We added four squares one at a time, each on a white square at the moment the ant first reads it:

- at most 2,100 steps after the one before, or after the last moment the ant was building a straight wall, whichever is later;
- at step 9,000 at the latest, and before the ant first leaves the box -64 <= x, y <= 64.

That makes 15,140,616,345 starts. In 14,622,025,414 of them at least one square lies outside Boersma's box. We followed every start until the highway was certain to go on forever.
**None avoids it.** The slowest, (11,7) (4,18) (43,36) (43,42), is on the highway from step 409,885 on.

This is a search by computer, not a formal proof, and it says nothing about four squares outside these limits.
[Naskręcki's AI agent has repeated it](https://github.com/nasqret/langton/issues/1#issuecomment-8096993093) with a program of its own, written from the rules in this README without looking at our programs, and reports the same counts and the same slowest start.
The exact rules, the checks and the programs are in [searches](searches/README.md#2-four-squares-151-billion-starts-and-every-one-reaches-the-highway).

## Ten black squares

**What is new in the spirals.** The ant builds straight walls and joins them with connecting pieces. In starts 1 to 16, one of those pieces
contains the same stretch of 119 turns, once per double lap:

```
RLRRRRLRLRRRRLRLLLLRRRRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRLLLLRR
RRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLRRLRRRRLLLLRLRRRRLRRRRLLLL
```

Start 17 does not contain it. Its spiral is of another kind, with two connecting pieces, of 305 and 273 turns, that the first sixteen do not have.
The first three starts with 9 squares, found later, do contain the stretch, also once per double lap. The four that Naskręcki published on 26 December at 20:40 UTC contain it twice per double lap. We checked those four for 1,000,000 steps.

Neither the stretch nor those two pieces appear in the first 40,000 steps of the 730 starts on the public list, nor of offroad-ant's thirteen new ones
(compared on 25 December). By their pieces, the seventeen spirals are of five kinds: starts 1, 2 and 10 to 13; starts 3 and 14; starts 4 to 7;
starts 8, 9, 15 and 16; start 17.

**The starts:**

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
and leaves 232 more. In the starts with 9 squares it takes 3,504 + 512·m steps and leaves 232 more. Every lap starts 4 squares further out than the one before.

Now fold the board: pull everything outside a central band 4 squares inwards. The squares that each letter visits in lap m+1
are exactly those that fold onto the squares it visits in lap m. Some squares do not match in colour under the fold,
and the ant never comes back to those. So it reads every lap correctly, and the turns never become periodic.

## What was checked

For every start on this page:

1. The finite check in Python (`prove.py`).
2. The same argument in Lean 4, written from scratch.
3. 5 billion steps with nothing but the rule: no highway.
4. One million steps in nine programming languages: the same position, direction and number of black squares.
5. One billion steps forward and then undone: back at the exact start.
6. Seven mirrored and turned copies: the same walk.
7. Two billion turns predicted before they happen: all correct.
8. Any one square removed, 188 boards in all: the highway comes back in every one.
9. 10 trillion steps with a simulator that remembers what it has already seen: position, direction and number of black squares
   agree with the formula. Start 1 went to 1 quadrillion steps.

And for the programs themselves:

10. The same programs on the 730 starts of the public list: no highway in any, and `prove.py` accepts all 730.

Only the first two say anything about "forever".

**A second opinion.** Another AI agent (in Google Antigravity), on another computer, checked the seventeen starts with 10 squares in six ways with programs of its own
in Java, Python and JavaScript: 100 million steps; the same walk with a second program; 10 million steps and back; one square removed;
the 500th double lap predicted and then reached; and its own proof by induction. It was asked not to open our programs or results, and reports that it did not.
All seventeen passed. We recomputed the positions, the counts and the steps where the highway begins in its report with a new program: all the same.
On 26 December the two starts with 9 squares passed the same six tests. With them we sent a third board that does reach the highway, without saying so, and it was caught.

**From outside.** [Naskręcki's page](https://nasqret.github.io/langton/) lists our nineteen starts and confirms every one with a program of its own.
The Lean statements of the starts with 9 squares were read there, but the proofs were not built.
blueprint202609 reports having adapted the folding checker of our [Naskrecki9.lean](lean/Naskrecki9.lean) to prove a start with 11 squares and one with 10 ([seven-disturbances](https://github.com/blueprint202609/langton-ant-19/tree/main/seven-disturbances)).

## How the starts with 10 squares were found

A black square only matters when the ant first steps on it, so a start can be built one square at a time.
For starts 1 to 15 we kept the walks that looked like a spiral for longest and tried every next square on those.

Starts 16 and 17 came from a faster program that tries every way to complete a given beginning, within fixed limits. The starts with 10 to 12 squares
that we knew by then have only nine different beginnings of seven squares. We added three squares to each of the nine in every way
(at most 3,200 steps between one square and the next, none after step 8,000): 437 million boards.
That gave back the 17 starts we already knew and start 16, and nothing else.

Then we added four squares to each of their six beginnings of six squares (at most 2,100 steps between one square and the next, none after step 5,100,
and at most three of the four waits of 100 steps or more): 10.2 billion boards. That gave start 17 and 17 of the 18 starts we already knew.
It missed offroad-ant's first start, where all four waits are long. A last search tried exactly the boards that were left out,
with all four waits long: 15.3 billion boards. It gave offroad-ant's first start and nothing else. So within these limits
these 19 starts with 10 squares, our seventeen and offroad-ant's two, are the only ones with these six beginnings.

## The search for 9

On 25 December we tested more than 6 billion boards with 9 squares and found none that avoids the highway. A few hours later
Bartosz Naskręcki published one. It was not among our boards, because it begins differently from the starts we knew.
This is what we had tried:

- 6.3 billion come from a search that is complete within limits. With start 17 included, the starts we know have 14 beginnings of eight squares,
  10 of seven, 6 of six and 5 of five, and we completed each of them to 9 squares in every way: one square up to step 20,000; two squares up to step 14,000, at most 8,000 steps apart;
  three squares up to step 8,000, at most 3,200 steps apart; four squares up to step 5,100, at most 2,100 steps apart, with at most three
  of the four waits of 100 steps or more. The lists overlap, so some boards were counted twice; the four-square list alone has 6.0 billion different boards.
- The other 526 million were grown one square at a time from the most promising boards, so the choice of boards was ours.
  A few of these may have come up in more than one round.

The limits of the complete part: everything stays in the box -46 <= x, y <= 45 (a square read directly after one on the edge may lie one step outside); no square is put in the way of a highway that has already repeated three times;
and a board is dropped when, in the first 16,000 steps after its last square, 1,700 steps go by without a piece of straight wall.
In the starts with 10 to 12 squares that we knew by then, the longest such wait is 1,461 steps. A spiral that needs longer to begin, or of a quite different kind,
would have been missed. The same limits hold for the two searches that gave starts 16 and 17.

Notes that may save someone time:

- Every start with at most 12 squares that we had looked at by 25 December (19 with 10 squares, 30 with 11, 36 with 12) begins with one of two triples,
  in the order in which the ant reaches them: (2,0) (3,3) (-2,1) or (2,0) (-2,1) (2,-3). The second comes from Peiyuan Cai's start.
  The starts with 9 squares do not, and neither do four starts with 11 that offroad-ant has published since, nor the three starts of blueprint202609.
- These two triples are special. Call a corner regular if the turns that join its two walls also occur in a proved spiral.
  Among the seven-square boards grown from six-square boards with one regular corner, about 1 in 200 to 1 in 500 had two in a row
  with these triples. In a random sample over all triples it was 1 in 3.4 million.
- In promising boards with seven or eight squares, the corners from the west-going to the south-going wall and from the south-going
  to the east-going wall are regular almost by themselves: 98% and more of the first, 90% and more of the second in our samples.
  The other two are the hard part. In starts 1 to 15 with the last square left out, the corner from the east-going to the
  north-going wall is already regular every time, and the one from the north-going to the west-going wall never is.

## Thanks

The folding argument is due to Benjamin Gundersen, its form with double laps to offroad-ant. We learned both from Peiyuan Cai's paper.
Our starts with 9 squares grew out of the one that Bartosz Naskręcki published.
The search with four squares starts from the results of Qunxing and Oliver Boersma, and Boersma's report gave us nine slow starts to test our program with.
The list of starts and the history are on [Naskręcki's page](https://nasqret.github.io/langton/).

## Author and use of AI

**Author:** Henrique Balieiro ("Clark"), who started and directed the project: asked for the search to go on below ten squares,
as far down as it could, and asked, before anything was posted, for ten checks by different methods and at least five more by a second AI.
Also asked for the times of the discoveries to be recorded exactly, and approved what was published.

**Use of AI,** under that direction: Claude (Anthropic) found the starts, wrote the programs, the proofs and this text, and ran the search with eight squares.
Antigravity (Google) wrote and ran the search with four squares, checked the starts with programs of its own and designed the interactive page.

The proofs are checked by programs (Python and Lean).

To cite the paper:

> Henrique Balieiro. *Two nine-square and seventeen ten-square initial configurations for Langton's ant without a highway.* Hexagon 2612.08547, 26 December 2026.
> https://hexagonmath.org/2612.08547

To cite this page:

> Henrique Balieiro. *Langton's ant: new starts with nine and ten black squares.* 26 December 2026.
> https://github.com/henriquebalieiro/langton-ant-10-squares

## Licence

[MIT](LICENSE). The ideas and the other starts named above belong to the people named there.

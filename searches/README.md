# The two big searches, with their exact limits

**English** · [Português](README.pt-BR.md)

Both are searches by computer, not formal proofs. They say nothing about starts outside the limits given here.

In all of them the ant starts at (0,0) facing north, x grows to the east and y to the north. "Step t" is the reading that the ant makes
after t moves, so (0,0) is read at step 0.

A black square that the ant never reads makes no difference. So we build the starts along the way: we add the squares one at a time, and each new one
is a white square at the moment the ant reads it for the first time. The squares of a start are always listed in that order.

**What others have settled.** With up to three black squares the ant always reaches the highway, wherever they are
([Qunxing](https://github.com/Mutsu-Saki-841/Langton-Highway), a proof by computer). In small boxes around the ant every start has been run:
up to four squares in 21 × 21 ([Oliver Boersma](https://github.com/oliverboersma/langtons-ant-4x4/tree/main/near), now also proved in Lean),
up to six in 13 × 13, seven in 11 × 11 and nine in 9 × 9 ([Kenichi Osaki](https://github.com/To-marigi/langtons-ant-highway)). All of them reach the highway.

## 1. Eight squares: thirteen known beginnings of four, and four more

When we ran this search, on the morning of 26 December 2026, we knew 164 starts with at most 60 black squares from which the highway never comes: 3 with nine squares, 19 with ten, 34 with eleven, 60 with twelve,
and one for each number from 13 to 60. They are the public ones and ours. [prove.py](../prove.py) accepts all 164.
Later that day [blueprint202609](https://github.com/blueprint202609/langton-ant-19/tree/main/seven-disturbances) published three more. They begin with the same five squares as Naskręcki's start, so the table does not change.
Their first four squares are always one of these thirteen sets:

| First four squares | Boards with 8 squares | Without a highway |
|---|---:|---|
| (-2,1) (3,4) (4,4) (5,5), from Naskręcki's start | 4,530,195,571 | none |
| (1,-2) (1,1) (1,2) (1,7) | 2,796,322,300 | none |
| (-3,-2) (-4,-2) (-5,-1) (-3,1) | 2,836,857,368 | none |
| (2,0) (3,3) (-2,1) (7,-2) | 3,009,933,981 | none |
| (2,0) (3,3) (-2,1) (7,1) | 3,477,620,675 | none |
| (2,0) (-2,1) (2,-3) (1,9) | 3,719,834,703 | none |
| (0,-3) (0,-8) (1,-8) (5,-8) | 3,820,109,928 | none |
| (-1,-3) (-1,-4) (0,-6) (2,-5) | 3,853,723,086 | none |
| (2,0) (3,3) (-2,1) (7,-1) | 4,713,195,992 | none |
| (-1,-3) (1,1) (2,-3) (2,-2) | 7,613,721,111 | none |
| (-1,1) (-2,1) (2,0) (3,1) | 8,007,577,194 | none |
| (-2,-3) (0,-6) (1,-6) (2,-5) | 8,084,796,786 | none |
| (-2,-3) (0,-6) (2,-5) (3,-4) | 9,205,970,150 | none |
| **all thirteen** | **65,669,858,845** | **none** |

We added four squares to each of the thirteen in every way, within these limits:

- Each new square is read at most 2,100 steps after the one before, and at step 5,100 at the latest.
- The wait for the next square ends when the ant leaves the box -46 <= x, y <= 45, or when 312 turns in a row were the same as the turns 104 steps
  earlier, all within this wait (so not before its 416th step). So no square is put in the way of a highway that has already repeated three times.
- The box is checked after each move of a wait, but not right after a new square. So a square that the ant reads directly after one on the edge
  may lie one step outside the box. That is rare: 55 of the 2,796,322,300 boards in the second row. Whoever counts with a strict box gets 2,796,322,245 there.

After the last square the ant walked on. A board was dropped when about 1,700 steps went by without a piece of straight wall
(32 turns equal to the 32 before them, looked at every 16 steps), or when the ant got further than about 46 squares from the origin.
A board that lasted 16,000 steps would have been tried with `prove.py`. None lasted that long.

So the search would have missed a start that begins differently, one that turns a finished highway aside, one that grows far from the origin,
and one whose spiral sets in more slowly.

**Shorter lists.** We also cut the 164 starts after one to seven squares and completed them with one, two or three new ones.
With three, the limits are those above. With two, the squares are at most 4,000 steps apart and read by step 9,000;
with one, 6,000 and 12,000. These lists overlap a little.

| Squares | Boards | Without a highway |
|---:|---:|---|
| 8 | 334,363,233 | none |
| 7 | 294,020,141 | none |
| 6 | 272,148,389 | none |
| 5 | 242,529,510 | none |
| 4 | 174,900,369 | none |

**Programs.** [complete16.c](eight/complete16.c) ran the search. It moves sixteen ants at once and needs a processor with AVX-512.
[count.c](eight/count.c) was written separately and only counts the boards. It gives the same number for each of the thirteen beginnings and for the shorter lists.
Antigravity wrote a third counter from the rules on this page alone, and it gives the same number for the three beginnings we tried.

## 2. Four squares: 15.1 billion starts, and every one reaches the highway

**The question.** Do four black squares always lead to the highway? Nobody knows. Boersma's box of 21 × 21 is settled completely.
We went further out, but only along the ant's way.

**The family.** All sets of four black squares c1, c2, c3, c4 that can be built like this: when only the squares before it are black,
ci is a square that the ant reads for the first time, at step ti, with t1 < t2 < t3 < t4. And up to step ti

1. the step number is at most 9,000;
2. the ant is inside the box -64 <= x, y <= 64;
3. at most 2,100 steps have gone by since the square before was read, or since the last moment at which the ant was building a straight wall,
   whichever is later. (At such a moment its last 56 turns have period 32, and the last 32 are `RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR`, begun at any letter.)

There are exactly 15,140,616,345 of these starts. In 14,622,025,414 of them at least one square lies outside Boersma's box.

**The result.** From every one of them the ant ends up on the highway and stays on it forever.

The slowest is (11,7) (4,18) (43,36) (43,42): it is on the highway from step 409,885 on. Inside Boersma's box our slowest start needs 275,309 steps. Boersma's slowest, 353,829, is not in our family.

**What this does not say.** It is not a statement about every start with four squares. Not covered: a square that is read more than 2,100 steps after the one before
(apart from rule 3) or after step 9,000, for example far along a highway that is already running; and everything after the ant first leaves the box.

**Repeated from outside.** Naskręcki's AI agent has repeated the whole search with a program of its own, written from the rules in our README without looking at our programs.
It [reports](https://github.com/nasqret/langton/issues/1#issuecomment-8096993093) the same 47,448,170 beginnings with three squares, the same counts with four, the same slowest start, and none without a highway.

**How we know that the highway stays.** Seeing the 104 turns repeat is not enough, because a black square may still lie ahead. The program stops only when all of this holds:

- The last four periods of 104 turns were equal, and each one carried the ant by the same (±2, ±2).
- Measured along the way the highway goes, the squares of one period fit into a diagonal strip less than 16 wide. Each period is 4 further on,
  so a period never meets the one four periods before it.
- The last period lies ahead of all four black squares and of everything the ant had visited before those four periods.

Then every reading of the next period is the same as in the period before, and so on forever. The processor version asks for six periods and a strip less than 12 wide.

**Checks.**

- A second program, written from scratch, builds the same 47,448,170 beginnings of three squares, byte for byte, and a third one counts the same 15,140,616,345 starts.
- 2.4 million starts from the family went through a separate simulator that makes one move at a time: 1.8 million drawn evenly and 0.6 million pushed towards the limits. All reach the highway.
- One batch of 31,700,308 starts was run again on the processor, with the same code as on the graphics card: the same counts, the same steps and the same list of leftovers.
- 990,790 starts were compared one by one with another separate simulator: the same squares, and the same step at which the highway begins.
- For the nine slow starts in Boersma's report our program gives the same number of steps as the report.
- None of the 136 known starts with at most 32 squares from which the highway never comes passes the test, in 2 million steps each.

**Programs.** They are in [four](four/): the beginnings with three squares, the search on the graphics card, the part on the processor for the starts that take longer, and the tests.
The search took about 8 hours on one NVIDIA GeForce RTX 5070.

## Who did what

Claude (Anthropic) wrote and ran the search for eight squares. Antigravity (Google) wrote and ran the search for four. Each checked the other's part.

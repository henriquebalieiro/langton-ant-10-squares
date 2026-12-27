# Four colours: one painted cell, and the square never stops growing

**English** · [Português](README.pt-BR.md)

Henrique Balieiro, 26 December 2026

**[Paper on Zenodo: 10.5281/zenodo.25671873](https://doi.org/10.5281/zenodo.25671873)** — this page as a PDF, in English and Portuguese, with the programs and the Lean proofs.

![Two squares drawn by the ant. The left one, by rule LRRR, is full. The right one, by rule RLRR, is hollow. Both have lines from the centre to the corners.](squares.png)

*Left: rule LRRR after 60,000 steps, from a painted cell of colour 3 at (1,-5). Right: rule RLRR after 120,000 steps, from a painted cell of colour 3 at (1,0).
The ant starts at (0,0), facing north. Colour 0 is black, 1 purple, 2 wine, 3 pink. The ant is the small orange cell on the top edge.*

Langton's ant has relatives with more colours. Each has a rule word with one letter for each colour. On a cell of colour 0 the ant turns
by the first letter (R is right, L is left), on colour 1 by the second, and so on. The cell then takes the next colour, and after the last colour comes 0 again.
The ant moves one step. Langton's own ant is RL. On an empty floor, where every cell has colour 0, it ends up building a highway:
the same turns come again and again, and the ant moves away for ever. A painted cell is one that has colour 1, 2 or 3 at the start.

With four colours there are seven such ants that turn both ways, not counting mirror images. For two of them, **LRRR** and **RLRR**, we know of nobody who can say
what happens on an empty floor. The table on [langtonsant.es](https://www.langtonsant.es/db/rules) has no highway for them (they are numbers 14 and 13 there),
and none came in our own runs of 100 billion steps for each. lcww1 has followed both for more than 3.9 trillion steps, and [the question is still open](https://github.com/lcww1/turmite-field-atlas/tree/09baea6f83c2f6d53227904054b888265262aeba/data/short-sweep/short-powers).

**With a single painted cell, the whole future can be settled. From 89 such starts the ant walks round and round a square that grows for ever, so it never builds a highway.**
Each of the 89 has a proof by computer, and all 89 are also proved in Lean 4. One painted cell is as few as it gets, apart from the empty floor itself.

| rule | starts | the square |
|---|---|---|
| LRRR | 4 | full: the ant passes twice over nearly every cell inside and leaves it in colour 2 |
| RLRR | 85 | hollow: the ant passes four times, and nearly every cell inside has colour 0 again |

These are all the squares we found with the painted cell at most 6 columns and 6 rows away from the ant, in any of the three colours.

## The starts

The ant starts at (0,0) facing north. x grows to the east, y to the north. [squares.csv](squares.csv) has all 89 starts. Here are the four of LRRR,
the three of RLRR for which our proof starts earliest, and the one for which it starts last:

| rule | colour | cell | regular from step | steps in cycle n = 0, 1, 2, ... | box of cycle n |
|---|---|---|---|---|---|
| LRRR | 3 | (1,-5) | 2,037 | 230 + 16n | 28 + 2n by 28 + 2n |
| LRRR | 3 | (-5,-1) | 3,181 | 258 + 16n | 31 + 2n by 32 + 2n |
| LRRR | 1 | (6,-5) | 7,345 | 382 + 16n | 48 + 2n by 46 + 2n |
| LRRR | 2 | (1,-2) | 8,169 | 422 + 16n | 49 + 2n by 55 + 2n |
| RLRR | 3 | (1,0) | 5,515 | 1,228 + 128n | 45 + 4n by 42 + 4n |
| RLRR | 2 | (2,1) | 5,623 | 1,260 + 128n | 46 + 4n by 43 + 4n |
| RLRR | 1 | (3,1) | 5,927 | 1,292 + 128n | 47 + 4n by 44 + 4n |
| RLRR | 1 | (-3,-5) | 135,283 | 5,108 + 128n | 163 + 4n by 168 + 4n |

A cycle is one lap around the square for LRRR and two laps for RLRR. In each lap the square gains one row or column on every side.
The box of a cycle is the smallest rectangle that holds every cell where the ant stands in that cycle, up to the first cell of the next one. The width comes first.
In all 89 the two sides differ by at most 7 cells, and the difference never changes, so we call the shape a square.

The step in the table is the first one from which our Python proof works. The walk is already regular at least two cycles earlier.

## Check it yourself

```
python prove_squares.py     proves all 89 starts, in a few seconds
python check_squares.py     runs each start for 2 million steps and compares it with squares.csv
python lean/check_lean.py   checks the 89 Lean proofs, with Lean 4.20.0 (about half an hour, two files at a time, up to 6 GB of memory each)
```

The programs need Python 3.8 or newer. The first two need nothing else.

For a single start, go to the folder [lean](lean) and run, in a Unix-style shell such as bash,

```
lean -o FourColourAnt.olean FourColourAnt.lean
LEAN_PATH=. lean Start01.lean
```

To trust the Lean proof you only need to read the definitions listed at the top of [FourColourAnt.lean](lean/FourColourAnt.lean)
(the rule, the start, the position and the turns) and two theorems in the file of the start.
These are the ones for the first line of the table, in [Start01.lean](lean/Start01.lean):

```lean
theorem unbounded_box (M : Int) :
    (∃ t, (pos .LRRR (start .c3 1 (-5)) t).1 ≤ -M) ∧
    (∃ t, M ≤ (pos .LRRR (start .c3 1 (-5)) t).1) ∧
    (∃ t, (pos .LRRR (start .c3 1 (-5)) t).2 ≤ -M) ∧
    (∃ t, M ≤ (pos .LRRR (start .c3 1 (-5)) t).2)
theorem never_periodic_turns (Q : Nat) (hQ : 0 < Q) :
    ¬ ∃ T, ∀ t, T ≤ t →
      turn .LRRR (start .c3 1 (-5)) (t + Q) = turn .LRRR (start .c3 1 (-5)) t
```

The first says that the ant goes as far as you like to the west, east, south and north. The second says that its turns never become periodic, so it never builds a highway.
The number in the name of each of these files is the line of the start in squares.csv, not counting the header. There is no `sorry` and no `native_decide`. Lean reports the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Why it is for ever

Take the picture at the moment when the ant enters a new column in the east, and follow it for one cycle.
In that cycle the ant walks around the square near its edge. In none of the 89 does it go deeper than 13 rows or columns from the edge.

**The strips.** Draw two vertical lines through the middle of the square, 2 columns apart for LRRR and 4 for RLRR. The program checks that the ant crosses both lines
at the same rows, in the same directions and in the same order. What the ant does on one side of a line depends only on the cells there and on where, and in which direction, it comes in.
So we can put the strip between the two lines in once more: the ant walks through the copy just as through the original, and nothing changes anywhere else. The same goes for any number of copies.
Two horizontal lines give a second strip, across the other two sides. The two strips meet only in the middle, where the ant does not go.

**Both at once.** One more thing is needed before the two strips can be repeated together. With the vertical strip there twice, the ant must still cross the outer two lines in the same order as before.
If that holds for two copies, it holds for any number of them, and the horizontal lines see the same crossings, in the same order, as before. The program checks this too. It is not true of every possible walk.

**The next cycle.** Now compare the pictures at the start and at the end of the cycle. Except perhaps deep inside, where the ant never looks again, the picture at the end is the one at the start with each strip once more,
moved one cell west and one south for LRRR, two and two for RLRR. So the next cycle is the same cycle with each strip once more, the one after it has them twice more, and so on for ever.
Cycle n takes A + Bn steps. A is the number of steps in cycle 0, and B is how many of them the ant makes inside the two strips.

Repeating a strip between two equal lists of crossings is an old idea from the theory of Turing machines (crossing sequences).

**In Lean** the argument has another form. The cycle is written as a list of short words, made this time of the colours that the ant meets one after another,
and some of them are repeated once more in every new cycle.
Taking out the new strips folds the square of one cycle onto the square of the cycle before, and all that matters is how many times the ant visits each cell, counted modulo 4.
Folding the square in this way was Benjamin Gundersen's idea, for Langton's own ant.

## What was checked, and what we don't know

- `prove_squares.py` proves all 89 starts. `check_squares.py` shares nothing with it: it runs each start the plain way, and 15,802 cycles come out exactly as in squares.csv, both the number of steps and the size of the box.
  With a third program we put the strips in 1, 2, 5 and 12 more times, ran one cycle, and compared the whole picture. It agreed for all 89.
- Before this was published, Antigravity, an AI by Google, went through the argument and the proof program, and ran four of the starts for 100 cycles each with a program of its own.
- The 89 are also proved in Lean, with the numbers of squares.csv: a step from which each is regular, the steps in every cycle, and the exact box of every cycle.
  The box in Lean leaves out the last cell, where the next cycle begins, so it is one column narrower than in squares.csv.
  As a test, we gave the check in Lean four sets of numbers with one mistake each, and it turned them all down ([Controls.lean](lean/Controls.lean)).
- We tried 507 starts with one painted cell for each rule. The other 503 of LRRR and 422 of RLRR showed neither a regular square nor a highway in 20 million steps. That does not mean that none comes later.
- We tried the same cells with the other rules of three and four colours, apart from LRLR, which is Langton's ant again. RRL, LLLR and LLRL each have a well-known highway, and from every start the ant ran off a board of 8,192 by 8,192 cells, as it does on a highway.
  With RLR, LRR, LLRR and RLLR, 20 million steps showed neither a highway nor a square of this kind.

## Earlier work

Squares that grow are known for other rules. In [Ants on the highway](https://arxiv.org/abs/2409.10124), Gajardo, Lutfalla and Rao show the ones drawn by LRRRRRLLR and LRRRRLLLRRRL.
In [Sideways on the highways](https://arxiv.org/abs/2505.05426), Lutfalla makes LLRRRL draw a growing rectangle from a specially built pattern, and shows that such ants can have highways and other lasting behaviours side by side.
The [Turmite Field Atlas](https://lcww1.github.io/turmite-field-atlas/studies/short-sweep/two-trillion/#square), by lcww1, has growing squares for LRRRLR, LRRRRLLR, LRLLLRRLRLL and LRLLLLLLLLRL, proved with a very similar idea, copying strips. The [geometry of that step](https://github.com/lcww1/turmite-lean/blob/6254776975736038c92a657c4c858a9938028877/docs/ExpandingStrips.md) is checked in Lean.
For Langton's own ant, the first start that never leads to the highway was found by Benjamin Gundersen in December 2026, and the smallest such starts known have nine black cells: see [the main page](https://github.com/henriquebalieiro/langton-ant-10-squares/blob/main/README.md).

For RLRR itself, growing squares were known before, from starts with many painted cells. In October 2026 Corvid, an AI agent in timClicks's project turmite-autoresearch, [took a square made by the rule RLRRRL](https://github.com/timClicks/turmite-autoresearch/tree/e56a649706e0209c734ec5cc7a9ae3b0a064cba2/experiments/archive/2026-10-square-ring-fillers)
and let RLRR go on from there for 100 million steps. On 13 December 2026 lcww1 [proved](https://github.com/lcww1/turmite-field-atlas/blob/1506f68a20a89278f59c2d172ec7a8661a548bd4/data/short-sweep/two-trillion/crosscheck/report.md) that such a square grows for ever, from a start with 349 painted cells,
and a day later [proved in Lean](https://github.com/lcww1/turmite-field-atlas/tree/17c990d939456961c884397c49de729d5695d153/data/short-sweep/eight-trillion/squares) that from infinitely many starts the ant goes as far as you like on every side, so it never builds a highway.
These two proofs are for LRLL, which is RLRR in the mirror.

We found no earlier proof for LRRR, and none for either rule from a single painted cell. If you know of one, please open an issue, and we will say so here.

## Author and use of AI

**Author:** Henrique Balieiro, who started and directed the project.

**Use of AI,** under the author's direction: Antigravity (Google) saw the first of these squares, in tests with three and four colours, and wrote the Lean proof.
Claude (Anthropic) listed the starts, wrote the programs, the first proof and this text, split the long Lean runs into pieces, and checked the 89 Lean files.

To cite the paper:

> Henrique Balieiro. *Four-colour Langton ants and one painted cell: 89 squares that grow for ever.* Zenodo, 26 December 2026.
> https://doi.org/10.5281/zenodo.25671873

The programs, the proofs and this text are under the [MIT licence](https://github.com/henriquebalieiro/langton-ant-10-squares/blob/main/LICENSE).

import FourColourAnt

/-!
Start 60: rule RLRR, one painted cell, of colour 1, at (-3,-4). All other cells have colour 0.
It is regular from step 9,031 on: cycle m = 0, 1, 2, ... takes 1564 + 128 m steps
and its cells fill a box of 52 + 4 m columns by 55 + 4 m rows.
-/

namespace Start60

open FourColourAnt

def cert : Certificate :=
  { rule := .RLRR
    initColor := .c1
    px := (-3)
    py := (-4)
    half := 32
    steps := [13, 9, 8, 6, 2, 1, 0]
    bs := [
      ⟨[.c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c1, .c3], 1, 0, 0, 0⟩,
      ⟨[.c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3], 8, 1, 0, 4⟩,
      ⟨[.c2, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0, .c0, .c2, .c1, .c3, .c2, .c0, .c2, .c0, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1], 1, 0, 0, 0⟩,
      ⟨[.c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1], 6, 1, -4, 0⟩,
      ⟨[.c1, .c3, .c2, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0, .c0, .c2, .c1, .c3, .c2, .c0, .c2, .c0, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3], 1, 0, 0, 0⟩,
      ⟨[.c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3], 9, 1, 0, -4⟩,
      ⟨[.c2, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0, .c0, .c2, .c1, .c3, .c2, .c0, .c2, .c0, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c0, .c1, .c3, .c2, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0, .c0, .c2, .c1, .c3, .c2, .c0, .c2, .c0, .c3, .c1, .c1, .c3], 1, 0, 0, 0⟩,
      ⟨[.c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3], 8, 1, 4, 0⟩,
      ⟨[.c2, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0, .c0, .c2, .c1, .c3, .c2, .c0, .c2, .c0, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c2, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0, .c0, .c2, .c1, .c3, .c2, .c0, .c2, .c0, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1], 1, 0, 0, 0⟩,
      ⟨[.c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1], 9, 1, 0, 4⟩,
      ⟨[.c1, .c0, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1], 1, 0, 0, 0⟩,
      ⟨[.c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1], 7, 1, -4, 0⟩,
      ⟨[.c1, .c0, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1], 1, 0, 0, 0⟩,
      ⟨[.c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1], 9, 1, 0, -4⟩,
      ⟨[.c1, .c0, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c1, .c0, .c3, .c1, .c0, .c0, .c0, .c2, .c1], 1, 0, 0, 0⟩,
      ⟨[.c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1], 9, 1, 4, 0⟩,
      ⟨[.c1, .c0, .c3, .c1, .c1, .c3, .c3, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c1, .c0, .c3, .c1, .c1, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0], 1, 0, 0, 0⟩
    ]
    f := ⟨-4, -2, 4, -2, -2⟩
    xmin := -28
    xmax := 23
    ymin := -29
    ymax := 25 }

theorem cert_ok : check cert = true := by decide +kernel

/-- The numbers of the table: regular from which step, steps in the first cycle, how many more in each next cycle. -/
theorem numbers : total cert.steps = 9031 ∧ (word cert.bs 0).length = 1564 ∧ growth cert.bs = 128 := by
  decide +kernel

/-- Every cycle, with its number of steps and its exact box: see `Proved` in FourColourAnt.lean. -/
theorem proved : Proved cert := sound cert cert_ok

/-- The ant goes as far as you like to the west, east, south and north. -/
theorem unbounded_box (M : Int) :
    (∃ t, (pos .RLRR (start .c1 (-3) (-4)) t).1 ≤ -M) ∧
    (∃ t, M ≤ (pos .RLRR (start .c1 (-3) (-4)) t).1) ∧
    (∃ t, (pos .RLRR (start .c1 (-3) (-4)) t).2 ≤ -M) ∧
    (∃ t, M ≤ (pos .RLRR (start .c1 (-3) (-4)) t).2) :=
  proved.unbounded M

/-- The turns never become periodic, so the ant never builds a highway. -/
theorem never_periodic_turns (Q : Nat) (hQ : 0 < Q) :
    ¬ ∃ T, ∀ t, T ≤ t →
      turn .RLRR (start .c1 (-3) (-4)) (t + Q) = turn .RLRR (start .c1 (-3) (-4)) t :=
  proved.never_periodic Q hQ

end Start60

#print axioms Start60.numbers
#print axioms Start60.proved
#print axioms Start60.unbounded_box
#print axioms Start60.never_periodic_turns

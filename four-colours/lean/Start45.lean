import FourColourAnt

/-!
Start 45: rule RLRR, one painted cell, of colour 2, at (-2,-5). All other cells have colour 0.
It is regular from step 8,351 on: cycle m = 0, 1, 2, ... takes 1516 + 128 m steps
and its cells fill a box of 50 + 4 m columns by 54 + 4 m rows.
-/

namespace Start45

open FourColourAnt

def cert : Certificate :=
  { rule := .RLRR
    initColor := .c2
    px := (-2)
    py := (-5)
    half := 31
    steps := [13, 7, 4, 3, 2, 1, 0]
    bs := [
      ⟨[.c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c1, .c3], 1, 0, 0, 0⟩,
      ⟨[.c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3], 8, 1, 0, 4⟩,
      ⟨[.c2, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0, .c0, .c2, .c1, .c3, .c2, .c0, .c2, .c0, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1], 1, 0, 0, 0⟩,
      ⟨[.c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1], 10, 1, -4, 0⟩,
      ⟨[.c1, .c0, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1], 1, 0, 0, 0⟩,
      ⟨[.c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1], 9, 1, 0, -4⟩,
      ⟨[.c1, .c0, .c3, .c1, .c0, .c0, .c0, .c2, .c1], 1, 0, 0, 0⟩,
      ⟨[.c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1], 10, 1, 4, 0⟩,
      ⟨[.c1, .c0, .c3, .c1, .c0, .c1, .c3, .c2, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0, .c0, .c2, .c1, .c3, .c2, .c0, .c2, .c0, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1], 1, 0, 0, 0⟩,
      ⟨[.c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1], 9, 1, 0, 4⟩,
      ⟨[.c1, .c0], 1, 0, 0, 0⟩,
      ⟨[.c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3], 11, 1, -4, 0⟩,
      ⟨[.c2, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0, .c0, .c2, .c1, .c3, .c2, .c0, .c2, .c0, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c1, .c3], 1, 0, 0, 0⟩,
      ⟨[.c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3], 9, 1, 0, -4⟩,
      ⟨[.c2, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0, .c0, .c2, .c1, .c3, .c2, .c0, .c2, .c0, .c3, .c1, .c1, .c3], 1, 0, 0, 0⟩,
      ⟨[.c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3], 10, 1, 4, 0⟩,
      ⟨[.c2, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0, .c0, .c2, .c1, .c3, .c2, .c0, .c2, .c0, .c3, .c1, .c0, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c1, .c0, .c3, .c1, .c1, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0], 1, 0, 0, 0⟩
    ]
    f := ⟨-1, -2, 4, -2, -2⟩
    xmin := -26
    xmax := 23
    ymin := -28
    ymax := 25 }

theorem cert_ok : check cert = true := by decide +kernel

/-- The numbers of the table: regular from which step, steps in the first cycle, how many more in each next cycle. -/
theorem numbers : total cert.steps = 8351 ∧ (word cert.bs 0).length = 1516 ∧ growth cert.bs = 128 := by
  decide +kernel

/-- Every cycle, with its number of steps and its exact box: see `Proved` in FourColourAnt.lean. -/
theorem proved : Proved cert := sound cert cert_ok

/-- The ant goes as far as you like to the west, east, south and north. -/
theorem unbounded_box (M : Int) :
    (∃ t, (pos .RLRR (start .c2 (-2) (-5)) t).1 ≤ -M) ∧
    (∃ t, M ≤ (pos .RLRR (start .c2 (-2) (-5)) t).1) ∧
    (∃ t, (pos .RLRR (start .c2 (-2) (-5)) t).2 ≤ -M) ∧
    (∃ t, M ≤ (pos .RLRR (start .c2 (-2) (-5)) t).2) :=
  proved.unbounded M

/-- The turns never become periodic, so the ant never builds a highway. -/
theorem never_periodic_turns (Q : Nat) (hQ : 0 < Q) :
    ¬ ∃ T, ∀ t, T ≤ t →
      turn .RLRR (start .c2 (-2) (-5)) (t + Q) = turn .RLRR (start .c2 (-2) (-5)) t :=
  proved.never_periodic Q hQ

end Start45

#print axioms Start45.numbers
#print axioms Start45.proved
#print axioms Start45.unbounded_box
#print axioms Start45.never_periodic_turns

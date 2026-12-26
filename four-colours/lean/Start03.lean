import FourColourAnt

/-!
Start 3: rule LRRR, one painted cell, of colour 1, at (6,-5). All other cells have colour 0.
It is regular from step 7,345 on: cycle m = 0, 1, 2, ... takes 382 + 16 m steps
and its cells fill a box of 47 + 2 m columns by 46 + 2 m rows.
-/

namespace Start03

open FourColourAnt

def cert : Certificate :=
  { rule := .LRRR
    initColor := .c1
    px := 6
    py := (-5)
    half := 28
    steps := [12, 11, 10, 7, 5, 4, 0]
    bs := [
      ⟨[.c0, .c0, .c2, .c1, .c0, .c0], 1, 0, 0, 0⟩,
      ⟨[.c1, .c1, .c0, .c0], 14, 1, 0, 2⟩,
      ⟨[.c0, .c2, .c1, .c0, .c1, .c1, .c0, .c0, .c1, .c1, .c0, .c0, .c1, .c1, .c0, .c0, .c1, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c1, .c2, .c1, .c1, .c2, .c3, .c2, .c2, .c3, .c0, .c3, .c3, .c2, .c1, .c0, .c0, .c0, .c2, .c3, .c3, .c1, .c3, .c0, .c1, .c0, .c0, .c1, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0], 1, 0, 0, 0⟩,
      ⟨[.c1, .c1, .c0, .c0], 16, 1, -2, 0⟩,
      ⟨[.c0, .c2, .c1, .c0, .c1, .c1, .c0, .c0, .c1, .c1, .c0, .c0, .c1, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c1, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0], 1, 0, 0, 0⟩,
      ⟨[.c1, .c1, .c0, .c0], 12, 1, 0, -2⟩,
      ⟨[.c0, .c2, .c1, .c0, .c1, .c1, .c0, .c0, .c1, .c1, .c0, .c0, .c1, .c1, .c0, .c0, .c1, .c1, .c0, .c0, .c1, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c1, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0, .c1, .c1, .c0, .c0, .c1, .c1, .c0, .c0, .c1, .c1, .c0, .c0, .c1, .c1, .c0, .c0, .c1, .c1, .c0, .c0, .c1, .c1, .c0, .c1, .c1, .c0, .c0, .c0, .c2, .c1, .c0], 1, 0, 0, 0⟩,
      ⟨[.c0, .c1, .c1, .c0], 13, 1, 2, 0⟩
    ]
    f := ⟨0, -3, 2, -1, -1⟩
    xmin := -23
    xmax := 23
    ymin := -25
    ymax := 20 }

theorem cert_ok : check cert = true := by decide +kernel

/-- The numbers of the table: regular from which step, steps in the first cycle, how many more in each next cycle. -/
theorem numbers : total cert.steps = 7345 ∧ (word cert.bs 0).length = 382 ∧ growth cert.bs = 16 := by
  decide +kernel

/-- Every cycle, with its number of steps and its exact box: see `Proved` in FourColourAnt.lean. -/
theorem proved : Proved cert := sound cert cert_ok

/-- The ant goes as far as you like to the west, east, south and north. -/
theorem unbounded_box (M : Int) :
    (∃ t, (pos .LRRR (start .c1 6 (-5)) t).1 ≤ -M) ∧
    (∃ t, M ≤ (pos .LRRR (start .c1 6 (-5)) t).1) ∧
    (∃ t, (pos .LRRR (start .c1 6 (-5)) t).2 ≤ -M) ∧
    (∃ t, M ≤ (pos .LRRR (start .c1 6 (-5)) t).2) :=
  proved.unbounded M

/-- The turns never become periodic, so the ant never builds a highway. -/
theorem never_periodic_turns (Q : Nat) (hQ : 0 < Q) :
    ¬ ∃ T, ∀ t, T ≤ t →
      turn .LRRR (start .c1 6 (-5)) (t + Q) = turn .LRRR (start .c1 6 (-5)) t :=
  proved.never_periodic Q hQ

end Start03

#print axioms Start03.numbers
#print axioms Start03.proved
#print axioms Start03.unbounded_box
#print axioms Start03.never_periodic_turns

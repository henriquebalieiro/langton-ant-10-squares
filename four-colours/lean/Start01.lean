import FourColourAnt

/-!
Start 1: rule LRRR, one painted cell, of colour 3, at (1,-5). All other cells have colour 0.
It is regular from step 2,037 on: cycle m = 0, 1, 2, ... takes 230 + 16 m steps
and its cells fill a box of 27 + 2 m columns by 28 + 2 m rows.
-/

namespace Start01

open FourColourAnt

def cert : Certificate :=
  { rule := .LRRR
    initColor := .c3
    px := 1
    py := (-5)
    half := 18
    steps := [10, 9, 8, 7, 6, 5, 4, 2, 0]
    bs := [
      ⟨[.c0, .c0, .c2, .c1, .c0, .c0], 1, 0, 0, 0⟩,
      ⟨[.c1, .c1, .c0, .c0], 7, 1, 0, 2⟩,
      ⟨[.c0, .c2, .c1, .c0, .c1, .c2, .c1, .c1, .c2, .c3, .c2, .c2, .c3, .c0, .c3, .c3, .c2, .c1, .c0, .c0, .c0, .c2, .c3, .c3, .c1, .c3, .c0, .c1, .c0, .c0, .c1, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0, .c1, .c1, .c0, .c1, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0], 1, 0, 0, 0⟩,
      ⟨[.c1, .c1, .c0, .c0], 7, 1, -2, 0⟩,
      ⟨[.c0, .c2, .c1, .c0, .c1, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c1, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0], 1, 0, 0, 0⟩,
      ⟨[.c1, .c1, .c0, .c0], 10, 1, 0, -2⟩,
      ⟨[.c0, .c2, .c1, .c0, .c0], 1, 0, 0, 0⟩,
      ⟨[.c1, .c1, .c0, .c0], 11, 1, 2, 0⟩,
      ⟨[.c0, .c2, .c1, .c0, .c1, .c1, .c0], 1, 0, 0, 0⟩
    ]
    f := ⟨-2, -2, 2, -1, -1⟩
    xmin := -15
    xmax := 11
    ymin := -15
    ymax := 12 }

theorem cert_ok : check cert = true := by decide +kernel

/-- The numbers of the table: regular from which step, steps in the first cycle, how many more in each next cycle. -/
theorem numbers : total cert.steps = 2037 ∧ (word cert.bs 0).length = 230 ∧ growth cert.bs = 16 := by
  decide +kernel

/-- Every cycle, with its number of steps and its exact box: see `Proved` in FourColourAnt.lean. -/
theorem proved : Proved cert := sound cert cert_ok

/-- The ant goes as far as you like to the west, east, south and north. -/
theorem unbounded_box (M : Int) :
    (∃ t, (pos .LRRR (start .c3 1 (-5)) t).1 ≤ -M) ∧
    (∃ t, M ≤ (pos .LRRR (start .c3 1 (-5)) t).1) ∧
    (∃ t, (pos .LRRR (start .c3 1 (-5)) t).2 ≤ -M) ∧
    (∃ t, M ≤ (pos .LRRR (start .c3 1 (-5)) t).2) :=
  proved.unbounded M

/-- The turns never become periodic, so the ant never builds a highway. -/
theorem never_periodic_turns (Q : Nat) (hQ : 0 < Q) :
    ¬ ∃ T, ∀ t, T ≤ t →
      turn .LRRR (start .c3 1 (-5)) (t + Q) = turn .LRRR (start .c3 1 (-5)) t :=
  proved.never_periodic Q hQ

end Start01

#print axioms Start01.numbers
#print axioms Start01.proved
#print axioms Start01.unbounded_box
#print axioms Start01.never_periodic_turns

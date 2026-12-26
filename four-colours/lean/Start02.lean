import FourColourAnt

/-!
Start 2: rule LRRR, one painted cell, of colour 3, at (-5,-1). All other cells have colour 0.
It is regular from step 3,181 on: cycle m = 0, 1, 2, ... takes 258 + 16 m steps
and its cells fill a box of 30 + 2 m columns by 32 + 2 m rows.
-/

namespace Start02

open FourColourAnt

def cert : Certificate :=
  { rule := .LRRR
    initColor := .c3
    px := (-5)
    py := (-1)
    half := 19
    steps := [11, 10, 6, 5, 3, 2, 0]
    bs := [
      ⟨[.c0, .c0, .c2, .c1, .c0, .c0], 1, 0, 0, 0⟩,
      ⟨[.c1, .c1, .c0, .c0], 9, 1, 0, 2⟩,
      ⟨[.c0, .c2, .c1, .c0, .c1, .c1, .c0, .c0, .c1, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c1, .c1, .c0, .c0, .c1, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0], 1, 0, 0, 0⟩,
      ⟨[.c1, .c1, .c0, .c0], 8, 1, -2, 0⟩,
      ⟨[.c0, .c2, .c1, .c0, .c0, .c1, .c1, .c0, .c1, .c1, .c0, .c0, .c1, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c1, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0], 1, 0, 0, 0⟩,
      ⟨[.c1, .c1, .c0, .c0], 9, 1, 0, -2⟩,
      ⟨[.c0, .c2, .c1, .c0, .c1, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c1, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0], 1, 0, 0, 0⟩,
      ⟨[.c1, .c1, .c0, .c0], 9, 1, 2, 0⟩,
      ⟨[.c0, .c2, .c1, .c0, .c1, .c2, .c1, .c1, .c2, .c3, .c2, .c2, .c3, .c0, .c3, .c3, .c2, .c1, .c0, .c0, .c0, .c2, .c3, .c3, .c1, .c3, .c0, .c1, .c0, .c0, .c1, .c1, .c0], 1, 0, 0, 0⟩
    ]
    f := ⟨-1, -1, 2, -1, -1⟩
    xmin := -16
    xmax := 13
    ymin := -16
    ymax := 15 }

theorem cert_ok : check cert = true := by decide +kernel

/-- The numbers of the table: regular from which step, steps in the first cycle, how many more in each next cycle. -/
theorem numbers : total cert.steps = 3181 ∧ (word cert.bs 0).length = 258 ∧ growth cert.bs = 16 := by
  decide +kernel

/-- Every cycle, with its number of steps and its exact box: see `Proved` in FourColourAnt.lean. -/
theorem proved : Proved cert := sound cert cert_ok

/-- The ant goes as far as you like to the west, east, south and north. -/
theorem unbounded_box (M : Int) :
    (∃ t, (pos .LRRR (start .c3 (-5) (-1)) t).1 ≤ -M) ∧
    (∃ t, M ≤ (pos .LRRR (start .c3 (-5) (-1)) t).1) ∧
    (∃ t, (pos .LRRR (start .c3 (-5) (-1)) t).2 ≤ -M) ∧
    (∃ t, M ≤ (pos .LRRR (start .c3 (-5) (-1)) t).2) :=
  proved.unbounded M

/-- The turns never become periodic, so the ant never builds a highway. -/
theorem never_periodic_turns (Q : Nat) (hQ : 0 < Q) :
    ¬ ∃ T, ∀ t, T ≤ t →
      turn .LRRR (start .c3 (-5) (-1)) (t + Q) = turn .LRRR (start .c3 (-5) (-1)) t :=
  proved.never_periodic Q hQ

end Start02

#print axioms Start02.numbers
#print axioms Start02.proved
#print axioms Start02.unbounded_box
#print axioms Start02.never_periodic_turns

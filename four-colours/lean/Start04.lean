import FourColourAnt

/-!
Start 4: rule LRRR, one painted cell, of colour 2, at (1,-2). All other cells have colour 0.
It is regular from step 8,169 on: cycle m = 0, 1, 2, ... takes 422 + 16 m steps
and its cells fill a box of 48 + 2 m columns by 55 + 2 m rows.
-/

namespace Start04

open FourColourAnt

def cert : Certificate :=
  { rule := .LRRR
    initColor := .c2
    px := 1
    py := (-2)
    half := 30
    steps := [12, 11, 10, 9, 8, 7, 6, 5, 3, 0]
    bs := [
      ⟨[.c0, .c0, .c2, .c1, .c0, .c0], 1, 0, 0, 0⟩,
      ⟨[.c1, .c1, .c0, .c0], 22, 1, 0, 2⟩,
      ⟨[.c0, .c2, .c1, .c0, .c0, .c1, .c1, .c0, .c1, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0, .c1, .c1, .c0, .c0, .c1, .c1, .c0, .c0, .c1, .c1, .c0, .c1, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c1, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0], 1, 0, 0, 0⟩,
      ⟨[.c1, .c1, .c0, .c0], 13, 1, -2, 0⟩,
      ⟨[.c0, .c2, .c1, .c0, .c1, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c1, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0], 1, 0, 0, 0⟩,
      ⟨[.c1, .c1, .c0, .c0], 15, 1, 0, -2⟩,
      ⟨[.c0, .c2, .c1, .c0, .c1, .c1, .c0, .c0, .c1, .c1, .c0, .c0, .c1, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c1, .c2, .c1, .c1, .c2, .c3, .c2, .c2, .c3, .c0, .c3, .c2, .c2, .c1, .c0, .c0, .c0, .c2, .c3, .c3, .c1, .c3, .c0, .c1, .c0, .c0, .c1, .c1, .c0, .c0, .c1, .c1, .c0, .c0, .c1, .c1, .c0, .c0, .c1, .c1, .c0, .c0, .c0, .c2, .c1, .c0], 1, 0, 0, 0⟩,
      ⟨[.c0, .c1, .c1, .c0], 21, 1, 2, 0⟩
    ]
    f := ⟨-2, 0, 2, -1, -1⟩
    xmin := -26
    xmax := 21
    ymin := -27
    ymax := 27 }

theorem cert_ok : check cert = true := by decide +kernel

/-- The numbers of the table: regular from which step, steps in the first cycle, how many more in each next cycle. -/
theorem numbers : total cert.steps = 8169 ∧ (word cert.bs 0).length = 422 ∧ growth cert.bs = 16 := by
  decide +kernel

/-- Every cycle, with its number of steps and its exact box: see `Proved` in FourColourAnt.lean. -/
theorem proved : Proved cert := sound cert cert_ok

/-- The ant goes as far as you like to the west, east, south and north. -/
theorem unbounded_box (M : Int) :
    (∃ t, (pos .LRRR (start .c2 1 (-2)) t).1 ≤ -M) ∧
    (∃ t, M ≤ (pos .LRRR (start .c2 1 (-2)) t).1) ∧
    (∃ t, (pos .LRRR (start .c2 1 (-2)) t).2 ≤ -M) ∧
    (∃ t, M ≤ (pos .LRRR (start .c2 1 (-2)) t).2) :=
  proved.unbounded M

/-- The turns never become periodic, so the ant never builds a highway. -/
theorem never_periodic_turns (Q : Nat) (hQ : 0 < Q) :
    ¬ ∃ T, ∀ t, T ≤ t →
      turn .LRRR (start .c2 1 (-2)) (t + Q) = turn .LRRR (start .c2 1 (-2)) t :=
  proved.never_periodic Q hQ

end Start04

#print axioms Start04.numbers
#print axioms Start04.proved
#print axioms Start04.unbounded_box
#print axioms Start04.never_periodic_turns

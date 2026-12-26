import FourColourAnt

/-!
Start 72: rule RLRR, one painted cell, of colour 2, at (-1,3). All other cells have colour 0.
It is regular from step 11,745 on: cycle m = 0, 1, 2, ... takes 1676 + 128 m steps
and its cells fill a box of 60 + 4 m columns by 54 + 4 m rows.
-/

namespace Start72

open FourColourAnt

def cert : Certificate :=
  { rule := .RLRR
    initColor := .c2
    px := (-1)
    py := 3
    half := 34
    steps := [13, 11, 10, 8, 7, 6, 5, 0]
    bs := [
      ⟨[.c0, .c0, .c2, .c1, .c3, .c2, .c0, .c2, .c0, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1], 1, 0, 0, 0⟩,
      ⟨[.c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1], 6, 1, 0, 4⟩,
      ⟨[.c1, .c0, .c3, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c2, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0, .c0, .c2, .c1, .c3, .c2, .c0, .c2, .c0, .c3, .c1, .c1, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c1, .c3], 1, 0, 0, 0⟩,
      ⟨[.c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3], 11, 1, -4, 0⟩,
      ⟨[.c2, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0, .c0, .c2, .c1, .c3, .c2, .c0, .c2, .c0, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1], 1, 0, 0, 0⟩,
      ⟨[.c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1], 4, 1, 0, -4⟩,
      ⟨[.c1, .c3, .c2, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0, .c0, .c2, .c1, .c3, .c2, .c0, .c2, .c0, .c3, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c2, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0, .c0, .c2, .c1, .c3, .c2, .c0, .c2, .c0, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c2, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0, .c0, .c2, .c1, .c3, .c2, .c0, .c2, .c0], 1, 0, 0, 0⟩,
      ⟨[.c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3], 11, 1, 4, 0⟩,
      ⟨[.c2, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0, .c0, .c2, .c1, .c3, .c2, .c0, .c2, .c0, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c0, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c1, .c0, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c1, .c3], 1, 0, 0, 0⟩,
      ⟨[.c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3], 6, 1, 0, 4⟩,
      ⟨[.c2, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0, .c0, .c2, .c1, .c3, .c2, .c0, .c2, .c0, .c3, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c1, .c0, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1], 1, 0, 0, 0⟩,
      ⟨[.c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1], 12, 1, -4, 0⟩,
      ⟨[.c1, .c0, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1], 1, 0, 0, 0⟩,
      ⟨[.c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1], 5, 1, 0, -4⟩,
      ⟨[.c1, .c0, .c3, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c1, .c0, .c3, .c1, .c1, .c3, .c3, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c1, .c0, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1], 1, 0, 0, 0⟩,
      ⟨[.c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1], 11, 1, 4, 0⟩,
      ⟨[.c1, .c0, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c1, .c3, .c2, .c1, .c0, .c0, .c0, .c2, .c1, .c0], 1, 0, 0, 0⟩
    ]
    f := ⟨-1, -3, 4, -2, -2⟩
    xmin := -31
    xmax := 28
    ymin := -27
    ymax := 26 }

theorem cert_ok : check cert = true := by decide +kernel

/-- The numbers of the table: regular from which step, steps in the first cycle, how many more in each next cycle. -/
theorem numbers : total cert.steps = 11745 ∧ (word cert.bs 0).length = 1676 ∧ growth cert.bs = 128 := by
  decide +kernel

/-- Every cycle, with its number of steps and its exact box: see `Proved` in FourColourAnt.lean. -/
theorem proved : Proved cert := sound cert cert_ok

/-- The ant goes as far as you like to the west, east, south and north. -/
theorem unbounded_box (M : Int) :
    (∃ t, (pos .RLRR (start .c2 (-1) 3) t).1 ≤ -M) ∧
    (∃ t, M ≤ (pos .RLRR (start .c2 (-1) 3) t).1) ∧
    (∃ t, (pos .RLRR (start .c2 (-1) 3) t).2 ≤ -M) ∧
    (∃ t, M ≤ (pos .RLRR (start .c2 (-1) 3) t).2) :=
  proved.unbounded M

/-- The turns never become periodic, so the ant never builds a highway. -/
theorem never_periodic_turns (Q : Nat) (hQ : 0 < Q) :
    ¬ ∃ T, ∀ t, T ≤ t →
      turn .RLRR (start .c2 (-1) 3) (t + Q) = turn .RLRR (start .c2 (-1) 3) t :=
  proved.never_periodic Q hQ

end Start72

#print axioms Start72.numbers
#print axioms Start72.proved
#print axioms Start72.unbounded_box
#print axioms Start72.never_periodic_turns

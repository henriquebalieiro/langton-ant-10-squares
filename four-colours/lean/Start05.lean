import FourColourAnt

/-!
Start 5: rule RLRR, one painted cell, of colour 3, at (1,0). All other cells have colour 0.
It is regular from step 5,515 on: cycle m = 0, 1, 2, ... takes 1228 + 128 m steps
and its cells fill a box of 44 + 4 m columns by 42 + 4 m rows.
-/

namespace Start05

open FourColourAnt

def cert : Certificate :=
  { rule := .RLRR
    initColor := .c3
    px := 1
    py := 0
    half := 27
    steps := [12, 10, 8, 7, 3, 1, 0]
    bs := [
      ⟨[.c0, .c0, .c2, .c1, .c3, .c2, .c0, .c2, .c0, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1], 1, 0, 0, 0⟩,
      ⟨[.c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1], 7, 1, 0, 4⟩,
      ⟨[.c1, .c0, .c3, .c1, .c1, .c3, .c3, .c1, .c1, .c3], 1, 0, 0, 0⟩,
      ⟨[.c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3], 7, 1, -4, 0⟩,
      ⟨[.c2, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0, .c0, .c2, .c1, .c3, .c2, .c0, .c2, .c0, .c3, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c1, .c0], 1, 0, 0, 0⟩,
      ⟨[.c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3], 8, 1, 0, -4⟩,
      ⟨[.c2, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0, .c0, .c2, .c1, .c3, .c2, .c0, .c2, .c0, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1], 1, 0, 0, 0⟩,
      ⟨[.c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1], 8, 1, 4, 0⟩,
      ⟨[.c1, .c0, .c3, .c1, .c0, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c1, .c0], 1, 0, 0, 0⟩,
      ⟨[.c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3], 8, 1, 0, 4⟩,
      ⟨[.c2, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0, .c0, .c2, .c1, .c3, .c2, .c0, .c2, .c0, .c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1], 1, 0, 0, 0⟩,
      ⟨[.c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1], 8, 1, -4, 0⟩,
      ⟨[.c1, .c0, .c3, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c2, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0, .c0, .c2, .c1, .c3, .c2, .c0, .c2, .c0, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1], 1, 0, 0, 0⟩,
      ⟨[.c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3, .c3, .c1, .c0, .c0, .c0, .c2, .c1], 8, 1, 0, -4⟩,
      ⟨[.c1, .c0, .c3, .c1, .c1, .c3, .c3, .c1, .c1, .c3], 1, 0, 0, 0⟩,
      ⟨[.c3, .c1, .c0, .c0, .c0, .c2, .c1, .c2, .c2, .c0, .c2, .c3, .c3, .c1, .c1, .c3], 8, 1, 4, 0⟩,
      ⟨[.c2, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0, .c0, .c2, .c1, .c3, .c2, .c0, .c2, .c0, .c3, .c1, .c0, .c1, .c3, .c2, .c1, .c0, .c0, .c0, .c2, .c1, .c0], 1, 0, 0, 0⟩
    ]
    f := ⟨2, 0, 4, -2, -2⟩
    xmin := -20
    xmax := 23
    ymin := -20
    ymax := 21 }

theorem cert_ok : check cert = true := by decide +kernel

/-- The numbers of the table: regular from which step, steps in the first cycle, how many more in each next cycle. -/
theorem numbers : total cert.steps = 5515 ∧ (word cert.bs 0).length = 1228 ∧ growth cert.bs = 128 := by
  decide +kernel

/-- Every cycle, with its number of steps and its exact box: see `Proved` in FourColourAnt.lean. -/
theorem proved : Proved cert := sound cert cert_ok

/-- The ant goes as far as you like to the west, east, south and north. -/
theorem unbounded_box (M : Int) :
    (∃ t, (pos .RLRR (start .c3 1 0) t).1 ≤ -M) ∧
    (∃ t, M ≤ (pos .RLRR (start .c3 1 0) t).1) ∧
    (∃ t, (pos .RLRR (start .c3 1 0) t).2 ≤ -M) ∧
    (∃ t, M ≤ (pos .RLRR (start .c3 1 0) t).2) :=
  proved.unbounded M

/-- The turns never become periodic, so the ant never builds a highway. -/
theorem never_periodic_turns (Q : Nat) (hQ : 0 < Q) :
    ¬ ∃ T, ∀ t, T ≤ t →
      turn .RLRR (start .c3 1 0) (t + Q) = turn .RLRR (start .c3 1 0) t :=
  proved.never_periodic Q hQ

end Start05

#print axioms Start05.numbers
#print axioms Start05.proved
#print axioms Start05.unbounded_box
#print axioms Start05.never_periodic_turns

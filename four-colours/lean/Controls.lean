import FourColourAnt

/-!
Four sets of numbers with one mistake each. The check turns them all down, so it does look at the numbers.
The first and the last are right, to show that only the mistake matters.
-/

namespace Controls

open FourColourAnt

def right1 : Certificate :=
  { rule := .LRRR, initColor := .c3, px := 1, py := (-5), half := 18, steps := [10, 9, 8, 7, 6, 5, 4, 2, 0]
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
    xmin := -15, xmax := 11, ymin := -15, ymax := 12 }

/-- colour 2 in place of colour 3 -/
def wrongColour : Certificate :=
  { rule := .LRRR, initColor := .c2, px := 1, py := (-5), half := 18, steps := [10, 9, 8, 7, 6, 5, 4, 2, 0]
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
    xmin := -15, xmax := 11, ymin := -15, ymax := 12 }

/-- the painted cell one row further north -/
def wrongCell : Certificate :=
  { rule := .LRRR, initColor := .c3, px := 1, py := (-4), half := 18, steps := [10, 9, 8, 7, 6, 5, 4, 2, 0]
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
    xmin := -15, xmax := 11, ymin := -15, ymax := 12 }

/-- one wall of the first cycle one copy shorter -/
def shortWall : Certificate :=
  { rule := .LRRR, initColor := .c3, px := 1, py := (-5), half := 18, steps := [10, 9, 8, 7, 6, 5, 4, 2, 0]
    bs := [
      ⟨[.c0, .c0, .c2, .c1, .c0, .c0], 1, 0, 0, 0⟩,
      ⟨[.c1, .c1, .c0, .c0], 6, 1, 0, 2⟩,
      ⟨[.c0, .c2, .c1, .c0, .c1, .c2, .c1, .c1, .c2, .c3, .c2, .c2, .c3, .c0, .c3, .c3, .c2, .c1, .c0, .c0, .c0, .c2, .c3, .c3, .c1, .c3, .c0, .c1, .c0, .c0, .c1, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0, .c1, .c1, .c0, .c1, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0], 1, 0, 0, 0⟩,
      ⟨[.c1, .c1, .c0, .c0], 7, 1, -2, 0⟩,
      ⟨[.c0, .c2, .c1, .c0, .c1, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c1, .c1, .c0, .c0, .c0, .c2, .c1, .c0, .c0], 1, 0, 0, 0⟩,
      ⟨[.c1, .c1, .c0, .c0], 10, 1, 0, -2⟩,
      ⟨[.c0, .c2, .c1, .c0, .c0], 1, 0, 0, 0⟩,
      ⟨[.c1, .c1, .c0, .c0], 11, 1, 2, 0⟩,
      ⟨[.c0, .c2, .c1, .c0, .c1, .c1, .c0], 1, 0, 0, 0⟩
    ]
    f := ⟨-2, -2, 2, -1, -1⟩
    xmin := -15, xmax := 11, ymin := -15, ymax := 12 }

def right5 : Certificate :=
  { rule := .RLRR, initColor := .c3, px := 1, py := 0, half := 27, steps := [12, 10, 8, 7, 3, 1, 0]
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
    xmin := -20, xmax := 23, ymin := -20, ymax := 21 }

/-- a box with one column less in the east -/
def narrowBox : Certificate :=
  { rule := .RLRR, initColor := .c3, px := 1, py := 0, half := 27, steps := [12, 10, 8, 7, 3, 1, 0]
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
    xmin := -20, xmax := 22, ymin := -20, ymax := 21 }

theorem right1_ok : check right1 = true := by decide +kernel
theorem wrongColour_no : check wrongColour = false := by decide +kernel
theorem wrongCell_no : check wrongCell = false := by decide +kernel
theorem shortWall_no : check shortWall = false := by decide +kernel
theorem right5_ok : check right5 = true := by decide +kernel
theorem narrowBox_no : check narrowBox = false := by decide +kernel

end Controls

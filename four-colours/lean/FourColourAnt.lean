/-
Four-colour Langton's ants, rules LRRR and RLRR: from a single painted cell the ant walks round a square that grows for ever.

Each cell has a colour 0, 1, 2 or 3. The ant turns by the letter of the colour it stands on, L (left) or R (right),
the cell takes the next colour (0 comes after 3), and the ant moves one step.
The ant starts at (0,0) facing north; x grows to the east, y to the north.

This file has the rule and the general theorem. Each of the files Start01.lean to Start89.lean has the numbers of one start
and the theorems about it, and Controls.lean has four sets of wrong numbers that the check turns down.

To trust the result you only need to read `Color`, `Color.next`, `Rule`, `ruleTurn`, `Pose`, `Grid`, `mv`, `incCell`, `State`, `sees`,
`step`, `run`, `start`, `pos` and `turn` in Part 1, and the theorems `unbounded_box` and `never_periodic_turns` in each StartNN.lean.

Lean 4.20.0, core library only. No `sorry` and no `native_decide`.
The folding argument for Langton's own ant is due to Benjamin Gundersen. Here it is used with four colours, strips two or four cells wide,
and a shift, on the pattern of our Nine.lean.
-/

namespace FourColourAnt

/-!
Part 1: the 4-colour ant rules (LRRR and RLRR) and basic definitions.
-/

inductive Color where
  | c0
  | c1
  | c2
  | c3
deriving DecidableEq, Repr

def Color.next : Color → Color
  | .c0 => .c1
  | .c1 => .c2
  | .c2 => .c3
  | .c3 => .c0

def Color.add : Color → Color → Color
  | .c0, y => y
  | .c1, y => y.next
  | .c2, y => y.next.next
  | .c3, y => y.next.next.next

theorem Color.add_zero_left (a : Color) : Color.add .c0 a = a := rfl
theorem Color.add_zero_right (a : Color) : Color.add a .c0 = a := by cases a <;> rfl
theorem Color.add_comm (a b : Color) : Color.add a b = Color.add b a := by cases a <;> cases b <;> rfl
theorem Color.add_assoc (a b c : Color) : Color.add (Color.add a b) c = Color.add a (Color.add b c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem Color.add_c1_right (a : Color) : Color.add a .c1 = a.next := by cases a <;> rfl

def Color.fromNat (n : Nat) : Color :=
  match n % 4 with
  | 0 => .c0
  | 1 => .c1
  | 2 => .c2
  | _ => .c3

def Color.toNat : Color → Nat
  | .c0 => 0
  | .c1 => 1
  | .c2 => 2
  | .c3 => 3

theorem Color.fromNat_toNat (c : Color) : Color.fromNat c.toNat = c := by cases c <;> rfl

inductive Rule where
  | LRRR
  | RLRR
deriving DecidableEq, Repr

/-- `true` = turn left (L), `false` = turn right (R). -/
def ruleTurn : Rule → Color → Bool
  | .LRRR, .c0 => true
  | .LRRR, _   => false
  | .RLRR, .c1 => true
  | .RLRR, _   => false

structure Pose where
  x : Int
  y : Int
  dx : Int
  dy : Int
deriving DecidableEq, Repr

abbrev Grid := Int → Int → Color

/-- Turn and move one square. `isL = true` turns left `(-dy, dx)`, `false` turns right `(dy, -dx)`. -/
def mv (p : Pose) (isL : Bool) : Pose :=
  if isL then ⟨p.x - p.dy, p.y + p.dx, -p.dy, p.dx⟩ else ⟨p.x + p.dy, p.y - p.dx, p.dy, -p.dx⟩

/-- Increment colour at `(a, b)` modulo 4. -/
def incCell (B : Grid) (a b : Int) : Grid :=
  fun x y => if x = a ∧ y = b then (B x y).next else B x y

structure State where
  grid : Grid
  pose : Pose

def sees (s : State) : Color := s.grid s.pose.x s.pose.y

def step (r : Rule) (s : State) : State :=
  ⟨incCell s.grid s.pose.x s.pose.y, mv s.pose (ruleTurn r (sees s))⟩

def run (r : Rule) : Nat → State → State
  | 0, s => s
  | n + 1, s => run r n (step r s)

/-- Colour-0 floor except for a single painted cell `(px, py)` of colour `c`; ant at `(0,0)` facing north. -/
def start (c : Color) (px py : Int) : State :=
  ⟨fun x y => if x = px ∧ y = py then c else .c0, ⟨0, 0, 0, 1⟩⟩

/-- Position `(x, y)` of the ant after `t` steps. -/
def pos (r : Rule) (s : State) (t : Nat) : Int × Int :=
  ((run r t s).pose.x, (run r t s).pose.y)

/-- Turn (`true` = left, `false` = right) taken at step `t`. -/
def turn (r : Rule) (s : State) (t : Nat) : Bool :=
  ruleTurn r (sees (run r t s))

theorem run_add (r : Rule) (a b : Nat) (s : State) : run r (a + b) s = run r b (run r a s) := by
  induction a generalizing s with
  | zero => simp [run]
  | succ a ih => rw [Nat.succ_add]; simp only [run]; exact ih _


/-!
Part 2: colour words, visit counts mod 4, copies, and translations.
-/

def Reads (r : Rule) : List Color → Grid → Pose → Prop
  | [], _, _ => True
  | c :: t, B, p => B p.x p.y = c ∧ Reads r t (incCell B p.x p.y) (mv p (ruleTurn r c))

def endPose (r : Rule) : List Color → Pose → Pose
  | [], p => p
  | c :: t, p => endPose r t (mv p (ruleTurn r c))

def cells (r : Rule) : List Color → Pose → List (Int × Int)
  | [], _ => []
  | c :: t, p => (p.x, p.y) :: cells r t (mv p (ruleTurn r c))

/-- Number of times `z` occurs in `cs`, modulo 4. -/
def count4 (z : Int × Int) : List (Int × Int) → Color
  | [] => .c0
  | c :: cs => Color.add (if c = z then .c1 else .c0) (count4 z cs)

def advances (B : Grid) (cs : List (Int × Int)) : Grid :=
  fun x y => Color.add (B x y) (count4 (x, y) cs)

theorem cells_length (r : Rule) (w : List Color) (p : Pose) : (cells r w p).length = w.length := by
  induction w generalizing p with
  | nil => rfl
  | cons c t ih => simp [cells, ih]

theorem endPose_append (r : Rule) (a b : List Color) (p : Pose) :
    endPose r (a ++ b) p = endPose r b (endPose r a p) := by
  induction a generalizing p with
  | nil => rfl
  | cons c t ih => simp [endPose, ih]

theorem cells_append (r : Rule) (a b : List Color) (p : Pose) :
    cells r (a ++ b) p = cells r a p ++ cells r b (endPose r a p) := by
  induction a generalizing p with
  | nil => rfl
  | cons c t ih => simp [endPose, cells, ih]

theorem count4_append (z : Int × Int) (a b : List (Int × Int)) :
    count4 z (a ++ b) = Color.add (count4 z a) (count4 z b) := by
  induction a with
  | nil => simp [count4, Color.add_zero_left]
  | cons h t ih => simp [count4, ih, Color.add_assoc]

theorem advances_append (B : Grid) (a b : List (Int × Int)) :
    advances (advances B a) b = advances B (a ++ b) := by
  funext x y; simp [advances, count4_append, Color.add_assoc]

theorem advances_nil (B : Grid) : advances B [] = B := by
  funext x y; simp [advances, count4, Color.add_zero_right]

theorem incCell_eq_advances (B : Grid) (a b : Int) : incCell B a b = advances B [(a, b)] := by
  funext x y
  simp only [incCell, advances, count4, Prod.mk.injEq, Color.add_zero_right]
  by_cases h : x = a ∧ y = b
  · obtain ⟨rfl, rfl⟩ := h; simp [Color.add_c1_right]
  · have h' : ¬ (a = x ∧ b = y) := fun ⟨u, v⟩ => h ⟨u.symm, v.symm⟩
    simp [h, h', Color.add_zero_right]

theorem advances_cons (B : Grid) (c : Int × Int) (cs : List (Int × Int)) :
    advances (incCell B c.1 c.2) cs = advances B (c :: cs) := by
  rw [incCell_eq_advances, advances_append]; rfl

theorem run_of_reads (r : Rule) (w : List Color) (B : Grid) (p : Pose) (h : Reads r w B p) :
    run r w.length ⟨B, p⟩ = ⟨advances B (cells r w p), endPose r w p⟩ ∧
    (∀ i (hi : i < w.length), turn r ⟨B, p⟩ i = ruleTurn r w[i]) ∧
    (∀ i (hi' : i < (cells r w p).length), pos r ⟨B, p⟩ i = (cells r w p)[i]) := by
  induction w generalizing B p with
  | nil => simp [run, cells, endPose, advances_nil]
  | cons a t ih =>
    obtain ⟨h1, h2⟩ := h
    have hp : step r ⟨B, p⟩ = ⟨incCell B p.x p.y, mv p (ruleTurn r a)⟩ := by simp [step, sees, h1]
    obtain ⟨i1, i2, i3⟩ := ih _ _ h2
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.length_cons, run, hp, i1, cells, endPose]
      have := advances_cons B (p.x, p.y) (cells r t (mv p (ruleTurn r a)))
      simp only at this
      rw [this]
    · intro i hi
      cases i with
      | zero => simp [turn, run, sees, h1]
      | succ i =>
        have := i2 i (by simpa using hi)
        simp only [turn, run, hp] at this ⊢
        simpa using this
    · intro i hi'
      cases i with
      | zero => simp [pos, run, cells]
      | succ i =>
        have := i3 i (by simpa [cells] using hi')
        simp only [pos, run, hp, cells] at this ⊢
        simpa using this

theorem reads_append (r : Rule) (a b : List Color) (B : Grid) (p : Pose) :
    Reads r (a ++ b) B p ↔ Reads r a B p ∧ Reads r b (advances B (cells r a p)) (endPose r a p) := by
  induction a generalizing B p with
  | nil => simp [Reads, cells, endPose, advances_nil]
  | cons h t ih =>
    have := advances_cons B (p.x, p.y) (cells r t (mv p (ruleTurn r h)))
    simp only at this
    simp only [List.cons_append, Reads, cells, endPose, ih, this, and_assoc]

theorem advances_one (B : Grid) (a b : Int) (z : Int × Int) (cs : List (Int × Int)) :
    Color.add (advances B [(a, b)] z.1 z.2) (count4 z cs) = Color.add (B z.1 z.2) (count4 z ((a, b) :: cs)) := by
  show Color.add (Color.add (B z.1 z.2) (Color.add (if (a, b) = z then .c1 else .c0) .c0)) (count4 z cs) =
       Color.add (B z.1 z.2) (Color.add (if (a, b) = z then .c1 else .c0) (count4 z cs))
  rw [Color.add_zero_right, Color.add_assoc]

theorem reads_iff (r : Rule) (w : List Color) (B : Grid) (p : Pose) :
    Reads r w B p ↔ ∀ i (hi : i < w.length) (hi' : i < (cells r w p).length),
      Color.add (B ((cells r w p)[i]).1 ((cells r w p)[i]).2) (count4 ((cells r w p)[i]) ((cells r w p).take i)) = w[i] := by
  induction w generalizing B p with
  | nil => simp [Reads]
  | cons h t ih =>
    simp only [Reads, ih, cells]
    constructor
    · rintro ⟨h1, h2⟩ i hi hi'
      cases i with
      | zero => simpa [count4, Color.add_zero_right] using h1
      | succ i =>
        have := h2 i (by simpa using hi) (by simpa using hi')
        rw [incCell_eq_advances, advances_one] at this
        exact this
    · intro H
      refine ⟨by simpa [count4, Color.add_zero_right] using H 0 (by simp) (by simp), ?_⟩
      intro i hi hi'
      have := H (i + 1) (by simpa using hi) (by simpa using hi')
      rw [incCell_eq_advances, advances_one]
      exact this

/-! ## copies and translations -/

def rep : Nat → List Color → List Color
  | 0, _ => []
  | n + 1, w => rep n w ++ w

def Pose.shift (p : Pose) (a b : Int) : Pose := ⟨p.x + a, p.y + b, p.dx, p.dy⟩

def translate (a b : Int) (c : Int × Int) : Int × Int := (c.1 + a, c.2 + b)

theorem mv_shift (p : Pose) (a b : Int) (h : Bool) : mv (p.shift a b) h = (mv p h).shift a b := by
  cases h <;> simp [mv, Pose.shift] <;> omega

theorem endPose_shift (r : Rule) (w : List Color) (p : Pose) (a b : Int) :
    endPose r w (p.shift a b) = (endPose r w p).shift a b := by
  induction w generalizing p with
  | nil => rfl
  | cons h t ih => simp [endPose, mv_shift, ih]

theorem cells_shift (r : Rule) (w : List Color) (p : Pose) (a b : Int) :
    cells r w (p.shift a b) = (cells r w p).map (translate a b) := by
  induction w generalizing p with
  | nil => rfl
  | cons h t ih => simp only [cells, mv_shift, ih, List.map]; rfl

theorem shift_shift (p : Pose) (a b c d : Int) : (p.shift a b).shift c d = p.shift (a + c) (b + d) := by
  simp [Pose.shift]; omega

theorem shift_zero (p : Pose) : p.shift 0 0 = p := by simp [Pose.shift]

theorem rep_len (n : Nat) (w : List Color) : (rep n w).length = n * w.length := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simp [rep, ih, Nat.succ_mul]

theorem endPose_rep (r : Rule) (n : Nat) (w : List Color) (p : Pose) (ux uy : Int)
    (h : endPose r w p = p.shift ux uy) :
    endPose r (rep n w) p = p.shift (n * ux) (n * uy) := by
  induction n with
  | zero => simp [rep, endPose, shift_zero]
  | succ n ih =>
    rw [rep, endPose_append, ih, endPose_shift, h, shift_shift]
    congr 1 <;> rw [Int.natCast_succ, Int.add_mul] <;> omega

theorem reads_rep (r : Rule) (n : Nat) (w : List Color) (B : Grid) (p : Pose) :
    Reads r (rep n w) B p ↔ ∀ c < n, Reads r w (advances B (cells r (rep c w) p)) (endPose r (rep c w) p) := by
  induction n with
  | zero => simp [rep, Reads]
  | succ n ih =>
    rw [rep, reads_append, ih]
    constructor
    · rintro ⟨h1, h2⟩ c hc
      rcases Nat.lt_succ_iff_lt_or_eq.mp hc with h | rfl
      · exact h1 c h
      · exact h2
    · intro H
      exact ⟨fun c hc => H c (Nat.lt_succ_of_lt hc), H n (Nat.lt_succ_self n)⟩


/-!
Part 3: asymmetric shift-fold and rows of stride `d`.
-/

/-- Visit count mod 4 over copies `c' < c` that carry `l` to `z`. -/
def P (ux uy : Int) (z l : Int × Int) : Nat → Color
  | 0 => .c0
  | c + 1 => Color.add (P ux uy z l c) (if (l.1 + c * ux, l.2 + c * uy) = z then .c1 else .c0)

def S (ux uy : Int) (z : Int × Int) (c : Nat) : List (Int × Int) → Color
  | [] => .c0
  | l :: ls => Color.add (P ux uy z l c) (S ux uy z c ls)

theorem S_zero (ux uy : Int) (z : Int × Int) (ls : List (Int × Int)) : S ux uy z 0 ls = .c0 := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp [S, P, ih, Color.add_zero_left]

theorem add4_shuffle (a b c d : Color) :
    Color.add (Color.add a b) (Color.add c d) = Color.add (Color.add a c) (Color.add b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem S_succ (ux uy : Int) (z : Int × Int) (c : Nat) (ls : List (Int × Int)) :
    S ux uy z (c + 1) ls = Color.add (S ux uy z c ls) (count4 z (ls.map (translate (c * ux) (c * uy)))) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [S, ih, P, List.map, count4, translate]
    exact add4_shuffle _ _ _ _

/-- A wall step moves by `±d` along one axis and `0` along the other. -/
def Straight (d ux uy : Int) : Prop :=
  (ux = d ∧ uy = 0) ∨ (ux = -d ∧ uy = 0) ∨ (ux = 0 ∧ uy = d) ∨ (ux = 0 ∧ uy = -d)

theorem P_eq (d ux uy : Int) (hd : 0 < d) (z l : Int × Int) (c : Nat) (hu : Straight d ux uy ∨ c ≤ 1) :
    P ux uy z l c = if ∃ c' : Nat, c' < c ∧ l.1 + c' * ux = z.1 ∧ l.2 + c' * uy = z.2 then .c1 else .c0 := by
  induction c with
  | zero => simp [P]
  | succ c ih =>
    have ih := ih (by rcases hu with h | h; exact Or.inl h; exact Or.inr (by omega))
    simp only [P]
    by_cases hz : (l.1 + c * ux, l.2 + c * uy) = z
    · have hno : ¬ ∃ c' : Nat, c' < c ∧ l.1 + c' * ux = z.1 ∧ l.2 + c' * uy = z.2 := by
        rintro ⟨c', hc', h1, h2⟩
        rw [← hz] at h1 h2
        simp only at h1 h2
        rcases hu with hu | hu
        · rcases hu with ⟨hux, huy⟩ | ⟨hux, huy⟩ | ⟨hux, huy⟩ | ⟨hux, huy⟩
          · rw [hux] at h1
            have : (c' : Int) * d = (c : Int) * d := by omega
            have : (c' : Int) = (c : Int) := Int.eq_of_mul_eq_mul_right (by omega) this
            omega
          · rw [hux, Int.mul_neg, Int.mul_neg] at h1
            have : (c' : Int) * d = (c : Int) * d := by omega
            have : (c' : Int) = (c : Int) := Int.eq_of_mul_eq_mul_right (by omega) this
            omega
          · rw [huy] at h2
            have : (c' : Int) * d = (c : Int) * d := by omega
            have : (c' : Int) = (c : Int) := Int.eq_of_mul_eq_mul_right (by omega) this
            omega
          · rw [huy, Int.mul_neg, Int.mul_neg] at h2
            have : (c' : Int) * d = (c : Int) * d := by omega
            have : (c' : Int) = (c : Int) := Int.eq_of_mul_eq_mul_right (by omega) this
            omega
        · omega
      have hex : ∃ c' : Nat, c' < c + 1 ∧ l.1 + c' * ux = z.1 ∧ l.2 + c' * uy = z.2 :=
        ⟨c, Nat.lt_succ_self c, by rw [← hz], by rw [← hz]⟩
      rw [ih, if_neg hno, if_pos hz, if_pos hex, Color.add_zero_left]
    · rw [ih, if_neg hz, Color.add_zero_right]
      have heq : (∃ c' : Nat, c' < c ∧ l.1 + c' * ux = z.1 ∧ l.2 + c' * uy = z.2) ↔
                 (∃ c' : Nat, c' < c + 1 ∧ l.1 + c' * ux = z.1 ∧ l.2 + c' * uy = z.2) := by
        constructor
        · rintro ⟨c', h, h'⟩; exact ⟨c', by omega, h'⟩
        · rintro ⟨c', h, h1, h2⟩
          refine ⟨c', ?_, h1, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
          · exact h
          · exact absurd (Prod.ext h1 h2) hz
      by_cases h : ∃ c' : Nat, c' < c ∧ l.1 + c' * ux = z.1 ∧ l.2 + c' * uy = z.2
      · rw [if_pos h, if_pos (heq.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (heq.mpr h'))]

/-! ## blocks of a cycle -/

structure Block where
  w : List Color
  a : Nat
  k : Nat
  ux : Int
  uy : Int
deriving Repr

def Block.n (b : Block) (m : Nat) : Nat := b.a + b.k * m

def KindOK (r : Rule) (d : Int) (b : Block) (p : Pose) : Prop :=
  1 ≤ b.a ∧ ((endPose r b.w p = p.shift b.ux b.uy ∧ Straight d b.ux b.uy) ∨
             (b.a = 1 ∧ b.k = 0 ∧ b.ux = 0 ∧ b.uy = 0))

theorem endPose_copy {r : Rule} {d : Int} {b : Block} {p : Pose} (h : KindOK r d b p)
    (m c : Nat) (hc : c < b.n m) (s t : Int) :
    endPose r (rep c b.w) (p.shift s t) = p.shift (s + c * b.ux) (t + c * b.uy) := by
  rcases h.2 with ⟨h1, _⟩ | ⟨h1, h2, _, _⟩
  · have : endPose r b.w (p.shift s t) = (p.shift s t).shift b.ux b.uy := by
      rw [endPose_shift, h1, shift_shift, shift_shift, Int.add_comm s, Int.add_comm t]
    rw [endPose_rep r c b.w _ _ _ this, shift_shift]
  · have : c = 0 := by simp only [Block.n, h1, h2] at hc; omega
    subst this
    simp [rep, endPose]

theorem map_translate (ls : List (Int × Int)) (s t a b : Int) :
    ls.map (translate (s + a) (t + b)) = (ls.map (translate s t)).map (translate a b) := by
  rw [List.map_map]; congr 1; funext c; simp [translate]; omega

theorem count4_rep {r : Rule} {d : Int} {b : Block} {p : Pose} (h : KindOK r d b p)
    (m : Nat) (z : Int × Int) (s t : Int) :
    ∀ c, c ≤ b.n m → count4 z (cells r (rep c b.w) (p.shift s t)) = S b.ux b.uy z c ((cells r b.w p).map (translate s t)) := by
  intro c
  induction c with
  | zero => intro _; simp [rep, cells, count4, S_zero]
  | succ c ih =>
    intro hc
    rw [rep, cells_append, count4_append, ih (by omega), endPose_copy h m c (by omega), cells_shift, map_translate, S_succ]

/-! ## the asymmetric shift-fold -/

/-- One-dimensional shift-fold for strip `(cut, cut + d]` and per-cycle shift `s ∈ [-d, 0]`. -/
def fold1 (cut d s v : Int) : Int :=
  if v ≤ cut + d + s then v - s else v - s - d

structure Fold where
  cx : Int
  cy : Int
  d : Int
  sx : Int
  sy : Int
deriving Repr

def fold (f : Fold) (z : Int × Int) : Int × Int :=
  (fold1 f.cx f.d f.sx z.1, fold1 f.cy f.d f.sy z.2)

def F (f : Fold) : Nat → Int × Int → Int × Int
  | 0, z => z
  | m + 1, z => F f m (fold f z)

def FoldOK (f : Fold) : Prop :=
  0 < f.d ∧ -f.d ≤ f.sx ∧ f.sx ≤ 0 ∧ -f.d ≤ f.sy ∧ f.sy ≤ 0

def LowOK (cut d s L gL : Int) : Prop :=
  (gL = s ∧ L ≤ cut + d) ∨ (gL = s + d ∧ cut + d < L)

def HighOK (cut d s R gR : Int) : Prop :=
  (gR = s ∧ R ≤ cut) ∨ (gR = s + d ∧ cut < R)

def AxisOK (cut d s l g u : Int) (a k : Nat) : Prop :=
  (u = 0 ∧ LowOK cut d s l g ∧ HighOK cut d s l g) ∨
  (u = d ∧ LowOK cut d s l g ∧ HighOK cut d s (l + d * ((a : Int) - 1)) (g + d * k)) ∨
  (u = -d ∧ LowOK cut d s (l - d * ((a : Int) - 1)) (g - d * k) ∧ HighOK cut d s l g)

def Row (l g u : Int) (a k m : Nat) (v : Int) : Prop :=
  ∃ c : Nat, c < a + k * m ∧ l + m * g + c * u = v

theorem row_zero (l g : Int) (a k m : Nat) (v : Int) (ha : 1 ≤ a) :
    Row l g 0 a k m v ↔ l + m * g = v := by
  constructor
  · rintro ⟨c, _, h⟩; simpa using h
  · intro h; exact ⟨0, by omega, by simpa using h⟩

theorem fold1_cases (cut d s v : Int) :
    (v ≤ cut + d + s ∧ fold1 cut d s v = v - s) ∨ (cut + d + s < v ∧ fold1 cut d s v = v - s - d) := by
  unfold fold1
  by_cases h : v ≤ cut + d + s
  · left; exact ⟨h, if_pos h⟩
  · right; exact ⟨by omega, if_neg h⟩

private theorem mul_nat_nonpos {m : Nat} {s : Int} (hs : s ≤ 0) : (m : Int) * s ≤ 0 :=
  Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m) hs

private theorem mul_nat_nonneg {m : Nat} {t : Int} (ht : 0 ≤ t) : 0 ≤ (m : Int) * t :=
  Int.mul_nonneg (Int.natCast_nonneg m) ht

theorem row_step (cut d s l g u : Int) (a k : Nat) (hd : 0 < d) (hs1 : -d ≤ s) (hs2 : s ≤ 0)
    (ha : 1 ≤ a) (h : AxisOK cut d s l g u a k) (m : Nat) (v : Int) :
    Row l g u a k (m + 1) v ↔ Row l g u a k m (fold1 cut d s v) := by
  have hw := fold1_cases cut d s v
  have hms : (m : Int) * s ≤ 0 := mul_nat_nonpos hs2
  have hmsd : 0 ≤ (m : Int) * (s + d) := mul_nat_nonneg (by omega)
  generalize fold1 cut d s v = w at hw ⊢
  rcases h with ⟨hu0, hL, hH⟩ | ⟨hud, hL, hH⟩ | ⟨hund, hL, hH⟩
  · -- u = 0
    subst hu0
    rw [row_zero _ _ _ _ _ _ ha, row_zero _ _ _ _ _ _ ha]
    rcases hL with ⟨hg, hL⟩ | ⟨hg, hL⟩ <;> rcases hH with ⟨heq, hH⟩ | ⟨heq, hH⟩
    · subst hg
      rcases hw with ⟨hv, rfl⟩ | ⟨hv, rfl⟩
      · constructor <;> intro h1 <;> rw [Int.natCast_succ, Int.add_mul] at * <;> omega
      · constructor
        · intro h1; rw [Int.natCast_succ, Int.add_mul] at h1; omega
        · intro h1; omega
    · omega
    · omega
    · subst hg
      rcases hw with ⟨hv, rfl⟩ | ⟨hv, rfl⟩
      · constructor
        · intro h1; rw [Int.natCast_succ, Int.add_mul] at h1; omega
        · intro h1; omega
      · constructor <;> intro h1 <;> rw [Int.natCast_succ, Int.add_mul] at * <;> omega
  · -- u = d
    rw [hud]
    unfold Row
    rcases hL with ⟨hg, hL⟩ | ⟨hg, hL⟩ <;> rcases hH with ⟨hk_eq, hH⟩ | ⟨hk_eq, hH⟩
    · -- g = s, g + d*k = s => k = 0
      rw [hg] at *
      have hk0 : k = 0 := by
        have : d * (k : Int) = 0 := by omega
        rcases Int.mul_eq_zero.mp this with h1 | h1 <;> omega
      subst hk0
      have hcomm : d * ((a : Int) - 1) = ((a : Int) - 1) * d := Int.mul_comm _ _
      rcases hw with ⟨hv, rfl⟩ | ⟨hv, rfl⟩
      · constructor
        · rintro ⟨c, hc, h1⟩
          refine ⟨c, hc, ?_⟩
          rw [Int.natCast_succ, Int.add_mul] at h1; omega
        · rintro ⟨c, hc, h1⟩
          refine ⟨c, hc, ?_⟩
          rw [Int.natCast_succ, Int.add_mul]; omega
      · constructor
        · rintro ⟨c, hc, h1⟩
          have hc1 : (c : Int) ≤ (a : Int) - 1 := by omega
          have hcd : (c : Int) * d ≤ ((a : Int) - 1) * d := Int.mul_le_mul_of_nonneg_right hc1 (by omega)
          rw [Int.natCast_succ, Int.add_mul] at h1; omega
        · rintro ⟨c, hc, h1⟩
          have hc1 : (c : Int) ≤ (a : Int) - 1 := by omega
          have hcd : (c : Int) * d ≤ ((a : Int) - 1) * d := Int.mul_le_mul_of_nonneg_right hc1 (by omega)
          omega
    · -- g = s, g + d*k = s + d => k = 1
      rw [hg] at *
      have hk1 : k = 1 := by
        have : d * (k : Int) = d * 1 := by omega
        have : (k : Int) = 1 := Int.eq_of_mul_eq_mul_left (by omega) this
        omega
      subst hk1
      have h1m : (1 : Nat) * m = m := Nat.one_mul m
      have h1m1 : (1 : Nat) * (m + 1) = m + 1 := Nat.one_mul (m + 1)
      have hcomm : d * ((a : Int) - 1) = ((a : Int) - 1) * d := Int.mul_comm _ _
      have hm_add : (m : Int) * (s + d) = (m : Int) * s + (m : Int) * d := Int.mul_add _ _ _
      rcases hw with ⟨hv, rfl⟩ | ⟨hv, rfl⟩
      · constructor
        · rintro ⟨c, hc, h1⟩
          rw [h1m1] at hc
          rw [Int.natCast_succ, Int.add_mul] at h1
          have hlt : c < a + m := by
            by_cases hlt' : c < a + m
            · exact hlt'
            · have hce : c = a + m := by omega
              subst hce
              have hmd : ((a + m : Nat) : Int) * d = ((a : Int) - 1) * d + d + (m : Int) * d := by
                rw [Int.natCast_add, Int.add_mul, Int.sub_mul, Int.one_mul]; omega
              omega
          exact ⟨c, by rw [h1m]; exact hlt, by omega⟩
        · rintro ⟨c, hc, h1⟩
          rw [h1m] at hc
          refine ⟨c, by rw [h1m1]; omega, ?_⟩
          rw [Int.natCast_succ, Int.add_mul]; omega
      · constructor
        · rintro ⟨c, hc, h1⟩
          rw [h1m1] at hc
          rw [Int.natCast_succ, Int.add_mul] at h1
          have hcpos : 1 ≤ c := by
            by_cases h0 : c = 0
            · subst h0; simp at h1; omega
            · omega
          refine ⟨c - 1, by rw [h1m]; omega, ?_⟩
          have hcs : ((c - 1 : Nat) : Int) * d = (c : Int) * d - d := by
            have : ((c - 1 : Nat) : Int) = (c : Int) - 1 := by omega
            rw [this, Int.sub_mul, Int.one_mul]
          omega
        · rintro ⟨c, hc, h1⟩
          rw [h1m] at hc
          refine ⟨c + 1, by rw [h1m1]; omega, ?_⟩
          rw [Int.natCast_succ, Int.add_mul, Int.natCast_succ, Int.add_mul]; omega
    · -- g = s + d, g + d*k = s => impossible
      have : 0 ≤ d * (k : Int) := Int.mul_nonneg (by omega) (Int.natCast_nonneg k)
      omega
    · -- g = s + d, g + d*k = s + d => k = 0
      rw [hg] at *
      have hk0 : k = 0 := by
        have : d * (k : Int) = 0 := by omega
        rcases Int.mul_eq_zero.mp this with h1 | h1 <;> omega
      subst hk0
      rcases hw with ⟨hv, rfl⟩ | ⟨hv, rfl⟩
      · constructor
        · rintro ⟨c, hc, h1⟩
          have hcd : 0 ≤ (c : Int) * d := Int.mul_nonneg (Int.natCast_nonneg c) (by omega)
          rw [Int.natCast_succ, Int.add_mul] at h1; omega
        · rintro ⟨c, hc, h1⟩
          have hcd : 0 ≤ (c : Int) * d := Int.mul_nonneg (Int.natCast_nonneg c) (by omega)
          omega
      · constructor
        · rintro ⟨c, hc, h1⟩
          refine ⟨c, hc, ?_⟩
          rw [Int.natCast_succ, Int.add_mul] at h1; omega
        · rintro ⟨c, hc, h1⟩
          refine ⟨c, hc, ?_⟩
          rw [Int.natCast_succ, Int.add_mul]; omega
  · -- u = -d
    rw [hund]
    unfold Row
    rcases hH with ⟨hg, hH⟩ | ⟨hg, hH⟩ <;> rcases hL with ⟨hk_eq, hL⟩ | ⟨hk_eq, hL⟩
    · -- g = s, g - d*k = s => k = 0
      rw [hg] at *
      have hk0 : k = 0 := by
        have : d * (k : Int) = 0 := by omega
        rcases Int.mul_eq_zero.mp this with h1 | h1 <;> omega
      subst hk0
      rcases hw with ⟨hv, rfl⟩ | ⟨hv, rfl⟩
      · constructor
        · rintro ⟨c, hc, h1⟩
          refine ⟨c, hc, ?_⟩
          rw [Int.natCast_succ, Int.add_mul] at h1; omega
        · rintro ⟨c, hc, h1⟩
          refine ⟨c, hc, ?_⟩
          rw [Int.natCast_succ, Int.add_mul]; omega
      · constructor
        · rintro ⟨c, hc, h1⟩
          have hcd : (c : Int) * (-d) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg c) (by omega)
          rw [Int.natCast_succ, Int.add_mul] at h1; omega
        · rintro ⟨c, hc, h1⟩
          have hcd : (c : Int) * (-d) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg c) (by omega)
          omega
    · -- g = s, g - d*k = s + d => impossible
      have : 0 ≤ d * (k : Int) := Int.mul_nonneg (by omega) (Int.natCast_nonneg k)
      omega
    · -- g = s + d, g - d*k = s => k = 1
      rw [hg] at *
      have hk1 : k = 1 := by
        have : d * (k : Int) = d * 1 := by omega
        have : (k : Int) = 1 := Int.eq_of_mul_eq_mul_left (by omega) this
        omega
      subst hk1
      have h1m : (1 : Nat) * m = m := Nat.one_mul m
      have h1m1 : (1 : Nat) * (m + 1) = m + 1 := Nat.one_mul (m + 1)
      have hcomm : d * ((a : Int) - 1) = ((a : Int) - 1) * d := Int.mul_comm _ _
      have hm_add : (m : Int) * (s + d) = (m : Int) * s + (m : Int) * d := Int.mul_add _ _ _
      rcases hw with ⟨hv, rfl⟩ | ⟨hv, rfl⟩
      · constructor
        · rintro ⟨c, hc, h1⟩
          rw [h1m1] at hc
          rw [Int.natCast_succ, Int.add_mul] at h1
          have hcpos : 1 ≤ c := by
            by_cases h0 : c = 0
            · subst h0; simp at h1; omega
            · omega
          refine ⟨c - 1, by rw [h1m]; omega, ?_⟩
          have hcs : ((c - 1 : Nat) : Int) * (-d) = (c : Int) * (-d) + d := by
            have : ((c - 1 : Nat) : Int) = (c : Int) - 1 := by omega
            rw [this, Int.sub_mul, Int.one_mul]; omega
          omega
        · rintro ⟨c, hc, h1⟩
          rw [h1m] at hc
          refine ⟨c + 1, by rw [h1m1]; omega, ?_⟩
          rw [Int.natCast_succ, Int.add_mul, Int.natCast_succ, Int.add_mul]; omega
      · constructor
        · rintro ⟨c, hc, h1⟩
          rw [h1m1] at hc
          rw [Int.natCast_succ, Int.add_mul] at h1
          have hlt : c < a + m := by
            by_cases hlt' : c < a + m
            · exact hlt'
            · have hce : c = a + m := by omega
              subst hce
              have hmd : ((a + m : Nat) : Int) * (-d) = -(((a : Int) - 1) * d) - d - (m : Int) * d := by
                rw [Int.natCast_add, Int.add_mul]
                have h1' : (a : Int) * (-d) = -(((a : Int) - 1) * d) - d := by
                  rw [Int.mul_neg, Int.sub_mul, Int.one_mul]; omega
                have h2' : (m : Int) * (-d) = -((m : Int) * d) := Int.mul_neg _ _
                omega
              omega
          exact ⟨c, by rw [h1m]; exact hlt, by omega⟩
        · rintro ⟨c, hc, h1⟩
          rw [h1m] at hc
          refine ⟨c, by rw [h1m1]; omega, ?_⟩
          rw [Int.natCast_succ, Int.add_mul]; omega
    · -- g = s + d, g - d*k = s + d => k = 0
      rw [hg] at *
      have hk0 : k = 0 := by
        have : d * (k : Int) = 0 := by omega
        rcases Int.mul_eq_zero.mp this with h1 | h1 <;> omega
      subst hk0
      have hcomm : d * ((a : Int) - 1) = ((a : Int) - 1) * d := Int.mul_comm _ _
      rcases hw with ⟨hv, rfl⟩ | ⟨hv, rfl⟩
      · constructor
        · rintro ⟨c, hc, h1⟩
          have hc1 : (c : Int) ≤ (a : Int) - 1 := by omega
          have hcd : (c : Int) * d ≤ ((a : Int) - 1) * d := Int.mul_le_mul_of_nonneg_right hc1 (by omega)
          have hneg : (c : Int) * (-d) = -((c : Int) * d) := Int.mul_neg _ _
          rw [Int.natCast_succ, Int.add_mul] at h1; omega
        · rintro ⟨c, hc, h1⟩
          have hc1 : (c : Int) ≤ (a : Int) - 1 := by omega
          have hcd : (c : Int) * d ≤ ((a : Int) - 1) * d := Int.mul_le_mul_of_nonneg_right hc1 (by omega)
          have hneg : (c : Int) * (-d) = -((c : Int) * d) := Int.mul_neg _ _
          omega
      · constructor
        · rintro ⟨c, hc, h1⟩
          refine ⟨c, hc, ?_⟩
          rw [Int.natCast_succ, Int.add_mul] at h1; omega
        · rintro ⟨c, hc, h1⟩
          refine ⟨c, hc, ?_⟩
          rw [Int.natCast_succ, Int.add_mul]; omega

/-! ## rows in two dimensions -/

def Hits (b : Block) (gx gy : Int) (l : Int × Int) (m : Nat) (z : Int × Int) : Prop :=
  ∃ c : Nat, c < b.n m ∧ l.1 + m * gx + c * b.ux = z.1 ∧ l.2 + m * gy + c * b.uy = z.2

def LetterOK (f : Fold) (b : Block) (gx gy : Int) (l : Int × Int) : Prop :=
  AxisOK f.cx f.d f.sx l.1 gx b.ux b.a b.k ∧
  AxisOK f.cy f.d f.sy l.2 gy b.uy b.a b.k ∧
  (b.ux = 0 ∨ b.uy = 0)

theorem hits_rows (b : Block) (gx gy : Int) (l : Int × Int) (m : Nat) (z : Int × Int)
    (hu : b.ux = 0 ∨ b.uy = 0) :
    Hits b gx gy l m z ↔ Row l.1 gx b.ux b.a b.k m z.1 ∧ Row l.2 gy b.uy b.a b.k m z.2 := by
  constructor
  · rintro ⟨c, h, h1, h2⟩; exact ⟨⟨c, h, h1⟩, ⟨c, h, h2⟩⟩
  · rintro ⟨⟨c, h, h1⟩, ⟨c', h', h2⟩⟩
    rcases hu with hu | hu
    · exact ⟨c', h', by rw [hu] at h1 ⊢; simpa using h1, h2⟩
    · exact ⟨c, h, h1, by rw [hu] at h2 ⊢; simpa using h2⟩

theorem hits_step {f : Fold} {b : Block} {gx gy : Int} {l : Int × Int} (hf : FoldOK f) (ha : 1 ≤ b.a)
    (h : LetterOK f b gx gy l) (m : Nat) (z : Int × Int) :
    Hits b gx gy l (m + 1) z ↔ Hits b gx gy l m (fold f z) := by
  rw [hits_rows _ _ _ _ _ _ h.2.2, hits_rows _ _ _ _ _ _ h.2.2,
    row_step _ _ _ _ _ _ _ _ hf.1 hf.2.1 hf.2.2.1 ha h.1,
    row_step _ _ _ _ _ _ _ _ hf.1 hf.2.2.2.1 hf.2.2.2.2 ha h.2.1]
  rfl

theorem hits_F {f : Fold} {b : Block} {gx gy : Int} {l : Int × Int} (hf : FoldOK f) (ha : 1 ≤ b.a)
    (h : LetterOK f b gx gy l) (m : Nat) (z : Int × Int) :
    Hits b gx gy l m z ↔ Hits b gx gy l 0 (F f m z) := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih => rw [hits_step hf ha h, ih]; rfl


/-!
Part 4: if cycle 0 is read correctly and the finite checks pass, every cycle `m` is read correctly.
-/

theorem P_hits {r : Rule} {d : Int} {b : Block} {p : Pose} (hd : 0 < d) (h : KindOK r d b p)
    (gx gy : Int) (l : Int × Int) (m c : Nat) (hc : c ≤ b.n m) (z : Int × Int) :
    P b.ux b.uy z (translate (m * gx) (m * gy) l) c =
    if ∃ c' : Nat, c' < c ∧ l.1 + m * gx + c' * b.ux = z.1 ∧ l.2 + m * gy + c' * b.uy = z.2 then .c1 else .c0 := by
  have hP := P_eq d b.ux b.uy hd z (translate (m * gx) (m * gy) l) c (by
    rcases h.2 with ⟨_, h1⟩ | ⟨h1, h2, _⟩
    · exact Or.inl h1
    · right; simp only [Block.n, h1, h2] at hc; omega)
  simpa only [translate] using hP

theorem S_congr (ux uy : Int) (z z0 : Int × Int) (c c0 : Nat) (s t s0 t0 : Int) (ls : List (Int × Int))
    (h : ∀ l ∈ ls, P ux uy z (translate s t l) c = P ux uy z0 (translate s0 t0 l) c0) :
    S ux uy z c (ls.map (translate s t)) = S ux uy z0 c0 (ls.map (translate s0 t0)) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map, S]
    rw [h l (by simp), ih (fun l hl => h l (by simp [hl]))]

theorem count4_block {r : Rule} {f : Fold} {b : Block} {p : Pose} {gx gy : Int}
    (hf : FoldOK f) (ht : KindOK r f.d b p)
    (hl : ∀ l ∈ cells r b.w p, LetterOK f b gx gy l) (m : Nat) (z : Int × Int) :
    count4 z (cells r (rep (b.n m) b.w) (p.shift (m * gx) (m * gy))) =
    count4 (F f m z) (cells r (rep (b.n 0) b.w) p) := by
  have e0 : p = p.shift ((0 : Nat) * gx) ((0 : Nat) * gy) := by simp [shift_zero]
  rw [count4_rep ht m z _ _ _ (Nat.le_refl _)]
  conv => rhs; rw [e0]
  rw [count4_rep ht 0 _ _ _ _ (Nat.le_refl _)]
  apply S_congr
  intro l hl'
  rw [P_hits hf.1 ht _ _ _ _ _ (Nat.le_refl _), P_hits hf.1 ht _ _ _ _ _ (Nat.le_refl _)]
  have heq := hits_F hf ht.1 (hl l hl') m z
  unfold Hits at heq
  by_cases h1 : ∃ c' : Nat, c' < b.n m ∧ l.1 + m * gx + c' * b.ux = z.1 ∧ l.2 + m * gy + c' * b.uy = z.2
  · rw [if_pos h1, if_pos (by simpa using heq.mp h1)]
  · rw [if_neg h1, if_neg (by intro h2; exact h1 (heq.mpr (by simpa using h2)))]

theorem count4_translate (a b : Int) (l : Int × Int) (ls : List (Int × Int)) :
    count4 (translate a b l) (ls.map (translate a b)) = count4 l ls := by
  induction ls with
  | nil => rfl
  | cons c ls ih =>
    simp only [List.map, count4, ih]
    congr 1
    by_cases h : c = l
    · subst h; simp [translate]
    · have h' : translate a b c ≠ translate a b l := by
        intro heq; apply h; simp only [translate, Prod.mk.injEq] at heq; exact Prod.ext (by omega) (by omega)
      simp [h, h']

theorem mem_rep (r : Rule) (w : List Color) (p : Pose) (x : Int × Int) (c : Nat) :
    ∀ n, c < n → x ∈ cells r w (endPose r (rep c w) p) → x ∈ cells r (rep n w) p := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h hx
    rw [rep, cells_append, List.mem_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · exact Or.inl (ih h hx)
    · exact Or.inr hx

/-- Compare copy indices along a straight wall when two letters hit the same square. -/
private theorem copy_diff_eq {d ux uy : Int} (hd : 0 < d) (hr : Straight d ux uy)
    {l1 l2 l1' l2' z1 z2 w1 w2 sx sy tx ty : Int} {c c' c0 d0 : Nat}
    (hz1 : l1 + sx + c * ux = z1) (hz2 : l2 + sy + c * uy = z2)
    (hw1 : l1 + tx + c0 * ux = w1) (hw2 : l2 + ty + c0 * uy = w2)
    (hy1 : l1' + sx + c' * ux = z1) (hy2 : l2' + sy + c' * uy = z2)
    (hx1 : l1' + tx + d0 * ux = w1) (hx2 : l2' + ty + d0 * uy = w2) :
    (c : Int) - c' = (c0 : Int) - d0 := by
  rcases hr with ⟨hux, huy⟩ | ⟨hux, huy⟩ | ⟨hux, huy⟩ | ⟨hux, huy⟩
  · rw [hux] at hz1 hw1 hy1 hx1
    have : ((c : Int) - c') * d = ((c0 : Int) - d0) * d := by rw [Int.sub_mul, Int.sub_mul]; omega
    exact Int.eq_of_mul_eq_mul_right (by omega) this
  · rw [hux, Int.mul_neg] at hz1 hw1 hy1 hx1
    have : ((c : Int) - c') * d = ((c0 : Int) - d0) * d := by rw [Int.sub_mul, Int.sub_mul]; omega
    exact Int.eq_of_mul_eq_mul_right (by omega) this
  · rw [huy] at hz2 hw2 hy2 hx2
    have : ((c : Int) - c') * d = ((c0 : Int) - d0) * d := by rw [Int.sub_mul, Int.sub_mul]; omega
    exact Int.eq_of_mul_eq_mul_right (by omega) this
  · rw [huy, Int.mul_neg] at hz2 hw2 hy2 hx2
    have : ((c : Int) - c') * d = ((c0 : Int) - d0) * d := by rw [Int.sub_mul, Int.sub_mul]; omega
    exact Int.eq_of_mul_eq_mul_right (by omega) this

theorem reads_block {r : Rule} {f : Fold} {b : Block} {p : Pose} {gx gy : Int}
    (hf : FoldOK f) (ht : KindOK r f.d b p)
    (hl : ∀ l ∈ cells r b.w p, LetterOK f b gx gy l) (Vis : Int × Int → Prop) (A0 Am : Grid) (m : Nat)
    (hV : ∀ z ∈ cells r (rep (b.n 0) b.w) p, Vis z)
    (hA : ∀ z : Int × Int, Vis (F f m z) → Am z.1 z.2 = A0 (F f m z).1 (F f m z).2)
    (h0 : Reads r (rep (b.n 0) b.w) A0 p) :
    Reads r (rep (b.n m) b.w) Am (p.shift (m * gx) (m * gy)) := by
  have e0 : p.shift ((0 : Nat) * gx) ((0 : Nat) * gy) = p := by simp [shift_zero]
  rw [reads_rep] at h0 ⊢
  intro c hc
  rw [reads_iff]
  intro j hj hj'
  have hjl : j < (cells r b.w p).length := by rw [cells_length]; exact hj
  have hmem : (cells r b.w p)[j] ∈ cells r b.w p := List.getElem_mem hjl
  generalize hldef : (cells r b.w p)[j] = l at hmem
  have cel : ∀ (m' c' : Nat), c' < b.n m' →
      cells r b.w (endPose r (rep c' b.w) (p.shift (m' * gx) (m' * gy))) =
      (cells r b.w p).map (translate (m' * gx + c' * b.ux) (m' * gy + c' * b.uy)) := by
    intro m' c' h'; rw [endPose_copy ht m' c' h', cells_shift]
  have hz : (cells r b.w (endPose r (rep c b.w) (p.shift (m * gx) (m * gy))))[j] =
      translate (m * gx + c * b.ux) (m * gy + c * b.uy) l := by
    simp only [cel m c hc, List.getElem_map, hldef]
  rw [hz]
  generalize hzdef : translate (m * gx + c * b.ux) (m * gy + c * b.uy) l = z
  have z1 : l.1 + m * gx + c * b.ux = z.1 := by rw [← hzdef]; simp only [translate]; omega
  have z2 : l.2 + m * gy + c * b.uy = z.2 := by rw [← hzdef]; simp only [translate]; omega
  obtain ⟨c0, hc0, w1, w2⟩ := (hits_F hf ht.1 (hl l hmem) m z).mp ⟨c, hc, z1, z2⟩
  have hz0 : translate ((0 : Nat) * gx + c0 * b.ux) ((0 : Nat) * gy + c0 * b.uy) l = F f m z := by
    apply Prod.ext
    · rw [← w1]; simp only [translate]; omega
    · rw [← w2]; simp only [translate]; omega
  have H := h0 c0 hc0
  rw [reads_iff] at H
  have cel0 := cel 0 c0 hc0
  rw [e0] at cel0
  have hj0 : j < (cells r b.w (endPose r (rep c0 b.w) p)).length := by rw [cells_length]; exact hj
  have H := H j hj hj0
  have hz0' : (cells r b.w (endPose r (rep c0 b.w) p))[j] = F f m z := by
    simp only [cel0, List.getElem_map, hldef, hz0]
  rw [hz0'] at H
  rw [← H]
  -- (c) earlier letters of the same copy
  have t3 : count4 z (List.take j (cells r b.w (endPose r (rep c b.w) (p.shift (m * gx) (m * gy))))) =
      count4 (F f m z) (List.take j (cells r b.w (endPose r (rep c0 b.w) p))) := by
    rw [cel m c hc, cel0, ← List.map_take, ← List.map_take, ← hzdef, count4_translate, hzdef, ← hz0, count4_translate]
  -- (a) colour at the start of the block
  have t1 : Am z.1 z.2 = A0 (F f m z).1 (F f m z).2 := by
    apply hA
    apply hV
    apply mem_rep r _ _ _ c0 _ hc0
    rw [← hz0']
    exact List.getElem_mem hj0
  -- (b) earlier copies of the block
  have t2 : count4 z (cells r (rep c b.w) (p.shift (m * gx) (m * gy))) =
      count4 (F f m z) (cells r (rep c0 b.w) p) := by
    rw [count4_rep ht m z _ _ c (by omega)]
    have := count4_rep ht 0 (F f m z) ((0 : Nat) * gx) ((0 : Nat) * gy) c0 (by omega)
    rw [e0] at this
    rw [this]
    apply S_congr
    intro l' hl'
    rw [P_hits hf.1 ht _ _ _ _ _ (by omega), P_hits hf.1 ht _ _ _ _ _ (by omega)]
    have Sim := hits_F hf ht.1 (hl l' hl') m z
    have heq : (∃ c' : Nat, c' < c ∧ l'.1 + m * gx + c' * b.ux = z.1 ∧ l'.2 + m * gy + c' * b.uy = z.2) ↔
               (∃ d0 : Nat, d0 < c0 ∧ l'.1 + (0 : Nat) * gx + d0 * b.ux = (F f m z).1 ∧ l'.2 + (0 : Nat) * gy + d0 * b.uy = (F f m z).2) := by
      rcases ht.2 with ⟨_, hr⟩ | ⟨ha, hk, _⟩
      · constructor
        · rintro ⟨c', h', y1, y2⟩
          obtain ⟨d0, hd0, x1, x2⟩ := Sim.mp ⟨c', by omega, y1, y2⟩
          have hd := copy_diff_eq hf.1 hr z1 z2 w1 w2 y1 y2 x1 x2
          exact ⟨d0, by omega, x1, x2⟩
        · rintro ⟨d0, h', x1, x2⟩
          obtain ⟨c', hc', y1, y2⟩ := Sim.mpr ⟨d0, by omega, x1, x2⟩
          have hd := copy_diff_eq hf.1 hr z1 z2 w1 w2 y1 y2 x1 x2
          exact ⟨c', by omega, y1, y2⟩
      · have c1 : c = 0 := by simp only [Block.n, ha, hk] at hc; omega
        have c2 : c0 = 0 := by simp only [Block.n, ha, hk] at hc0; omega
        subst c1; subst c2
        constructor <;> (rintro ⟨c', h', _⟩; omega)
    by_cases h1 : ∃ c' : Nat, c' < c ∧ l'.1 + m * gx + c' * b.ux = z.1 ∧ l'.2 + m * gy + c' * b.uy = z.2
    · rw [if_pos h1, if_pos (heq.mp h1)]
    · rw [if_neg h1, if_neg (fun h2 => h1 (heq.mpr h2))]
  show Color.add (Color.add (Am z.1 z.2) (count4 (z.1, z.2) _)) _ =
       Color.add (Color.add (A0 _ _) (count4 ((F f m z).1, (F f m z).2) _)) _
  rw [t1]
  show Color.add (Color.add _ (count4 z _)) _ = Color.add (Color.add _ (count4 (F f m z) _)) _
  rw [t2, t3]

/-! ## the whole cycle -/

def word : List Block → Nat → List Color
  | [], _ => []
  | b :: bs, m => rep (b.n m) b.w ++ word bs m

def growth : List Block → Nat
  | [] => 0
  | b :: bs => b.k * b.w.length + growth bs

theorem word_length (bs : List Block) (m : Nat) :
    (word bs m).length = (word bs 0).length + m * growth bs := by
  induction bs with
  | nil => simp [word, growth]
  | cons b bs ih =>
    simp only [word, List.length_append, rep_len, Block.n, growth, ih]
    rw [Nat.mul_zero, Nat.add_zero, Nat.add_mul, Nat.mul_add]
    have : b.k * m * b.w.length = m * (b.k * b.w.length) := by
      rw [Nat.mul_comm b.k m, Nat.mul_assoc]
    omega

def Good (r : Rule) (f : Fold) : List Block → Pose → Int → Int → Prop
  | [], _, _, _ => True
  | b :: bs, p, gx, gy =>
      KindOK r f.d b p ∧ (∀ l ∈ cells r b.w p, LetterOK f b gx gy l) ∧
      Good r f bs (endPose r (rep (b.n 0) b.w) p) (gx + b.k * b.ux) (gy + b.k * b.uy)

def drift : List Block → Int → Int → Int × Int
  | [], gx, gy => (gx, gy)
  | b :: bs, gx, gy => drift bs (gx + b.k * b.ux) (gy + b.k * b.uy)

theorem endPose_lap {r : Rule} {f : Fold} (bs : List Block) :
    ∀ {p : Pose} {gx gy : Int}, Good r f bs p gx gy → ∀ m : Nat,
      endPose r (word bs m) (p.shift (m * gx) (m * gy)) =
      (endPose r (word bs 0) p).shift (m * (drift bs gx gy).1) (m * (drift bs gx gy).2) := by
  induction bs with
  | nil => intro p gx gy _ m; simp [word, endPose, drift]
  | cons b bs ih =>
    intro p gx gy ⟨ht, _, hg⟩ m
    simp only [word, endPose_append, drift]
    have e1 : endPose r (rep (b.n m) b.w) (p.shift (m * gx) (m * gy)) =
        (endPose r (rep (b.n 0) b.w) p).shift (m * (gx + b.k * b.ux)) (m * (gy + b.k * b.uy)) := by
      rcases ht.2 with ⟨h1, _⟩ | ⟨ha, hk, hux, huy⟩
      · have hs1 : endPose r b.w (p.shift (m * gx) (m * gy)) = (p.shift (m * gx) (m * gy)).shift b.ux b.uy := by
          rw [endPose_shift, h1, shift_shift, shift_shift, Int.add_comm (m * gx), Int.add_comm (m * gy)]
        rw [endPose_rep r (b.n m) b.w _ _ _ hs1, endPose_rep r (b.n 0) b.w _ _ _ h1, shift_shift, shift_shift]
        simp only [Block.n, Nat.mul_zero, Nat.add_zero]
        congr 1
        · rw [Int.natCast_add, Int.natCast_mul, Int.add_mul, Int.mul_add]
          have : (b.k : Int) * (m : Int) * b.ux = (m : Int) * ((b.k : Int) * b.ux) := by
            rw [Int.mul_comm (b.k : Int) (m : Int), Int.mul_assoc]
          omega
        · rw [Int.natCast_add, Int.natCast_mul, Int.add_mul, Int.mul_add]
          have : (b.k : Int) * (m : Int) * b.uy = (m : Int) * ((b.k : Int) * b.uy) := by
            rw [Int.mul_comm (b.k : Int) (m : Int), Int.mul_assoc]
          omega
      · simp only [Block.n, ha, hk, hux, huy, Nat.zero_mul, Nat.add_zero, Int.natCast_zero, Int.zero_mul, Int.add_zero]
        rw [rep, rep, List.nil_append, endPose_shift]
    rw [e1, ih hg m]

theorem count4_lap {r : Rule} {f : Fold} (hf : FoldOK f) (bs : List Block) :
    ∀ {p : Pose} {gx gy : Int}, Good r f bs p gx gy → ∀ (m : Nat) (z : Int × Int),
      count4 z (cells r (word bs m) (p.shift (m * gx) (m * gy))) =
      count4 (F f m z) (cells r (word bs 0) p) := by
  induction bs with
  | nil => intro p gx gy _ m z; simp [word, cells, count4]
  | cons b bs ih =>
    intro p gx gy ⟨ht, hl, hg⟩ m z
    simp only [word, cells_append, count4_append]
    have e1 := count4_block hf ht hl m z
    have ep : endPose r (rep (b.n m) b.w) (p.shift (m * gx) (m * gy)) =
        (endPose r (rep (b.n 0) b.w) p).shift (m * (gx + b.k * b.ux)) (m * (gy + b.k * b.uy)) := by
      have hsub : Good r f [b] p gx gy := ⟨ht, hl, trivial⟩
      simpa [word, drift, endPose] using endPose_lap [b] hsub m
    rw [e1, ep, ih hg m z]

theorem reads_lap {r : Rule} {f : Fold} (hf : FoldOK f) (bs : List Block) :
    ∀ {p : Pose} {gx gy : Int} {Vis : Int × Int → Prop} {A0 Am : Grid} (m : Nat),
      Good r f bs p gx gy →
      (∀ z ∈ cells r (word bs 0) p, Vis z) →
      (∀ z : Int × Int, Vis (F f m z) → Am z.1 z.2 = A0 (F f m z).1 (F f m z).2) →
      Reads r (word bs 0) A0 p →
      Reads r (word bs m) Am (p.shift (m * gx) (m * gy)) := by
  induction bs with
  | nil => intro p gx gy Vis A0 Am m _ _ _ _; trivial
  | cons b bs ih =>
    intro p gx gy Vis A0 Am m ⟨ht, hl, hg⟩ hV hA h0
    simp only [word] at hV h0 ⊢
    rw [reads_append] at h0 ⊢
    have hV1 : ∀ z ∈ cells r (rep (b.n 0) b.w) p, Vis z := fun z hz =>
      hV z (by rw [cells_append, List.mem_append]; exact Or.inl hz)
    have hV2 : ∀ z ∈ cells r (word bs 0) (endPose r (rep (b.n 0) b.w) p), Vis z := fun z hz =>
      hV z (by rw [cells_append, List.mem_append]; exact Or.inr hz)
    have hr1 : Reads r (rep (b.n m) b.w) Am (p.shift (m * gx) (m * gy)) :=
      reads_block hf ht hl Vis A0 Am m hV1 hA h0.1
    refine ⟨hr1, ?_⟩
    have ep : endPose r (rep (b.n m) b.w) (p.shift (m * gx) (m * gy)) =
        (endPose r (rep (b.n 0) b.w) p).shift (m * (gx + b.k * b.ux)) (m * (gy + b.k * b.uy)) := by
      have hsub : Good r f [b] p gx gy := ⟨ht, hl, trivial⟩
      simpa [word, drift, endPose] using endPose_lap [b] hsub m
    rw [ep]
    apply ih m hg hV2 _ h0.2
    intro z hz
    simp only [advances]
    rw [hA z hz, count4_block hf ht hl m z]

/-! ## induction over all cycles `m = 0, 1, 2, ...` -/

def lapStart (bs : List Block) : Nat → Nat
  | 0 => 0
  | m + 1 => lapStart bs m + (word bs m).length

theorem F_add (f : Fold) (m k : Nat) (z : Int × Int) : F f (m + k) z = F f k (F f m z) := by
  induction m generalizing z with
  | zero => simp [F]
  | succ m ih =>
    have : m + 1 + k = (m + k) + 1 := by omega
    rw [this, F, ih (fold f z)]; rfl

theorem fold_F (f : Fold) (m : Nat) (z : Int × Int) : fold f (F f m z) = F f (m + 1) z := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih => exact ih (fold f z)

structure Valid (r : Rule) (f : Fold) (bs : List Block) (p0 : Pose) (gx gy : Int) (B0 : Grid) (Vis : Int × Int → Prop) : Prop where
  foldOK : FoldOK f
  good : Good r f bs p0 gx gy
  drift_eq : drift bs gx gy = (gx, gy)
  closes : endPose r (word bs 0) p0 = p0.shift gx gy
  reads0 : Reads r (word bs 0) B0 p0
  visited : ∀ z ∈ cells r (word bs 0) p0, Vis z
  leftover : ∀ z k, Vis (F f (k + 1) z) → advances B0 (cells r (word bs 0) p0) z.1 z.2 = B0 (fold f z).1 (fold f z).2

theorem all_laps {r : Rule} {f : Fold} {bs : List Block} {p0 : Pose} {gx gy : Int} {B0 : Grid} {Vis : Int × Int → Prop}
    (h : Valid r f bs p0 gx gy B0 Vis) (m : Nat) :
    (run r (lapStart bs m) ⟨B0, p0⟩).pose = p0.shift (m * gx) (m * gy) ∧
    (∀ z k, Vis (F f (m + k) z) → (run r (lapStart bs m) ⟨B0, p0⟩).grid z.1 z.2 = B0 (F f m z).1 (F f m z).2) := by
  induction m with
  | zero =>
    refine ⟨by simp [lapStart, run, shift_zero], fun z k _ => by simp [lapStart, run, F]⟩
  | succ m ih =>
    obtain ⟨hp, hB⟩ := ih
    generalize hs : run r (lapStart bs m) ⟨B0, p0⟩ = sm at hp hB
    obtain ⟨Bm, pm⟩ := sm
    simp only at hp hB
    subst hp
    have hrm : Reads r (word bs m) Bm (p0.shift (m * gx) (m * gy)) :=
      reads_lap h.foldOK bs m h.good h.visited (fun z hz => hB z 0 (by simpa using hz)) h.reads0
    have hrun := (run_of_reads r (word bs m) Bm (p0.shift (m * gx) (m * gy)) hrm).1
    have hstep : run r (lapStart bs (m + 1)) ⟨B0, p0⟩ =
        ⟨advances Bm (cells r (word bs m) (p0.shift (m * gx) (m * gy))),
         endPose r (word bs m) (p0.shift (m * gx) (m * gy))⟩ := by
      rw [lapStart, run_add, hs, hrun]
    rw [hstep]
    refine ⟨?_, ?_⟩
    · simp only
      rw [endPose_lap bs h.good m, h.drift_eq, h.closes, shift_shift]
      simp only
      congr 1 <;> rw [Int.natCast_succ, Int.add_mul] <;> omega
    · intro z k hz
      simp only [advances]
      have hF : F f (m + 1 + k) z = F f (m + (k + 1)) z := by congr 1; omega
      rw [hF] at hz
      rw [hB z (k + 1) hz, count4_lap h.foldOK bs h.good m z]
      rw [F_add] at hz
      have hleft := h.leftover (F f m z) k hz
      rw [fold_F] at hleft
      exact hleft

theorem cycle_reads {r : Rule} {f : Fold} {bs : List Block} {p0 : Pose} {gx gy : Int} {B0 : Grid} {Vis : Int × Int → Prop}
    (h : Valid r f bs p0 gx gy B0 Vis) (m : Nat) :
    Reads r (word bs m) (run r (lapStart bs m) ⟨B0, p0⟩).grid (p0.shift (m * gx) (m * gy)) := by
  obtain ⟨_, hB⟩ := all_laps h m
  exact reads_lap h.foldOK bs m h.good h.visited (fun z hz => hB z 0 (by simpa using hz)) h.reads0

/-! ## exact cycle bounding box and unbounded growth -/

def AxisInBox (d s lo hi coord g u : Int) (a k : Nat) : Prop :=
  (u = 0 ∧ lo ≤ coord ∧ coord ≤ hi ∧ s ≤ g ∧ g ≤ s + d) ∨
  (u = d ∧ lo ≤ coord ∧ coord + d * ((a : Int) - 1) ≤ hi ∧ s ≤ g ∧ g + d * k ≤ s + d) ∨
  (u = -d ∧ lo ≤ coord - d * ((a : Int) - 1) ∧ coord ≤ hi ∧ s ≤ g - d * k ∧ g ≤ s + d)

def CellInBox (f : Fold) (xmin xmax ymin ymax : Int) (b : Block) (gx gy : Int) (l : Int × Int) : Prop :=
  AxisInBox f.d f.sx xmin xmax l.1 gx b.ux b.a b.k ∧
  AxisInBox f.d f.sy ymin ymax l.2 gy b.uy b.a b.k

def BoxInside (r : Rule) (f : Fold) (xmin xmax ymin ymax : Int) : List Block → Pose → Int → Int → Prop
  | [], _, _, _ => True
  | b :: bs, p, gx, gy =>
      (∀ l ∈ cells r b.w p, CellInBox f xmin xmax ymin ymax b gx gy l) ∧
      BoxInside r f xmin xmax ymin ymax bs (endPose r (rep (b.n 0) b.w) p) (gx + b.k * b.ux) (gy + b.k * b.uy)

private theorem axis_in_box_step {d s lo hi coord g u : Int} {a k m c : Nat}
    (hd : 0 < d) (hc : c < a + k * m) (h : AxisInBox d s lo hi coord g u a k) :
    lo + m * s ≤ coord + (m * g + c * u) ∧ coord + (m * g + c * u) ≤ hi + m * (s + d) := by
  have hcn : (c : Int) ≤ (a : Int) - 1 + (k : Int) * (m : Int) := by omega
  rcases h with ⟨hu0, h1, h2, h3, h4⟩ | ⟨hud, h1, h2, h3, h4⟩ | ⟨hund, h1, h2, h3, h4⟩
  · rw [hu0]
    have hmg1 : (m : Int) * s ≤ (m : Int) * g := Int.mul_le_mul_of_nonneg_left h3 (Int.natCast_nonneg m)
    have hmg2 : (m : Int) * g ≤ (m : Int) * (s + d) := Int.mul_le_mul_of_nonneg_left h4 (Int.natCast_nonneg m)
    omega
  · rw [hud]
    have hcd0 : 0 ≤ (c : Int) * d := Int.mul_nonneg (Int.natCast_nonneg c) (by omega)
    have hcd1 : (c : Int) * d ≤ ((a : Int) - 1 + (k : Int) * (m : Int)) * d :=
      Int.mul_le_mul_of_nonneg_right hcn (by omega)
    have hmg1 : (m : Int) * s ≤ (m : Int) * g := Int.mul_le_mul_of_nonneg_left h3 (Int.natCast_nonneg m)
    have hmg2 : (m : Int) * (g + d * k) ≤ (m : Int) * (s + d) :=
      Int.mul_le_mul_of_nonneg_left h4 (Int.natCast_nonneg m)
    have hexp : ((a : Int) - 1 + (k : Int) * (m : Int)) * d = d * ((a : Int) - 1) + (m : Int) * (d * k) := by
      rw [Int.add_mul, Int.mul_comm ((a : Int) - 1) d]
      have : (k : Int) * (m : Int) * d = (m : Int) * (d * k) := by
        rw [Int.mul_comm (k : Int) (m : Int), Int.mul_assoc, Int.mul_comm (k : Int) d]
      omega
    have hexp2 : (m : Int) * (g + d * k) = (m : Int) * g + (m : Int) * (d * k) := Int.mul_add _ _ _
    omega
  · rw [hund]
    have hcd0 : (c : Int) * (-d) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg c) (by omega)
    have hcd1 : (c : Int) * d ≤ ((a : Int) - 1 + (k : Int) * (m : Int)) * d :=
      Int.mul_le_mul_of_nonneg_right hcn (by omega)
    have hneg : (c : Int) * (-d) = -((c : Int) * d) := Int.mul_neg _ _
    have hmg1 : (m : Int) * s ≤ (m : Int) * (g - d * k) :=
      Int.mul_le_mul_of_nonneg_left h3 (Int.natCast_nonneg m)
    have hmg2 : (m : Int) * g ≤ (m : Int) * (s + d) :=
      Int.mul_le_mul_of_nonneg_left h4 (Int.natCast_nonneg m)
    have hexp : ((a : Int) - 1 + (k : Int) * (m : Int)) * d = d * ((a : Int) - 1) + (m : Int) * (d * k) := by
      rw [Int.add_mul, Int.mul_comm ((a : Int) - 1) d]
      have : (k : Int) * (m : Int) * d = (m : Int) * (d * k) := by
        rw [Int.mul_comm (k : Int) (m : Int), Int.mul_assoc, Int.mul_comm (k : Int) d]
      omega
    have hexp2 : (m : Int) * (g - d * k) = (m : Int) * g - (m : Int) * (d * k) := Int.mul_sub _ _ _
    omega

private theorem block_cells_in_box {r : Rule} {f : Fold} {xmin xmax ymin ymax : Int} {b : Block} {p : Pose} {gx gy : Int}
    (hf : FoldOK f) (ht : KindOK r f.d b p)
    (hbox : ∀ l ∈ cells r b.w p, CellInBox f xmin xmax ymin ymax b gx gy l) (m : Nat) :
    ∀ z ∈ cells r (rep (b.n m) b.w) (p.shift (m * gx) (m * gy)),
      xmin + m * f.sx ≤ z.1 ∧ z.1 ≤ xmax + m * (f.sx + f.d) ∧
      ymin + m * f.sy ≤ z.2 ∧ z.2 ≤ ymax + m * (f.sy + f.d) := by
  have hmem_rep : ∀ (n : Nat) (z : Int × Int),
      z ∈ cells r (rep n b.w) (p.shift (m * gx) (m * gy)) → n ≤ b.n m →
      ∃ c < n, ∃ l ∈ cells r b.w p, z = translate (m * gx + c * b.ux) (m * gy + c * b.uy) l := by
    intro n
    induction n with
    | zero => intro z hz _; simp [rep, cells] at hz
    | succ n ih =>
      intro z hz hle
      rw [rep, cells_append, List.mem_append] at hz
      rcases hz with hz | hz
      · obtain ⟨c, hc, l, hl', rfl⟩ := ih z hz (by omega)
        exact ⟨c, by omega, l, hl', rfl⟩
      · rw [endPose_copy ht m n (by omega), cells_shift, List.mem_map] at hz
        obtain ⟨l, hl', rfl⟩ := hz
        exact ⟨n, Nat.lt_succ_self n, l, hl', rfl⟩
  intro z hz
  obtain ⟨c, hc, l, hl', rfl⟩ := hmem_rep (b.n m) z hz (Nat.le_refl _)
  obtain ⟨hx_box, hy_box⟩ := hbox l hl'
  have hx := axis_in_box_step hf.1 hc hx_box
  have hy := axis_in_box_step hf.1 hc hy_box
  exact ⟨hx.1, hx.2, hy.1, hy.2⟩

theorem lap_cells_in_box {r : Rule} {f : Fold} {xmin xmax ymin ymax : Int}
    (hf : FoldOK f) (bs : List Block) :
    ∀ {p : Pose} {gx gy : Int}, Good r f bs p gx gy → BoxInside r f xmin xmax ymin ymax bs p gx gy →
    ∀ (m : Nat) (z : Int × Int), z ∈ cells r (word bs m) (p.shift (m * gx) (m * gy)) →
      xmin + m * f.sx ≤ z.1 ∧ z.1 ≤ xmax + m * (f.sx + f.d) ∧
      ymin + m * f.sy ≤ z.2 ∧ z.2 ≤ ymax + m * (f.sy + f.d) := by
  induction bs with
  | nil => intro p gx gy _ _ m z hz; simp [word, cells] at hz
  | cons b bs ih =>
    intro p gx gy ⟨ht, hl, hg⟩ ⟨hb, hbs⟩ m z hz
    simp only [word, cells_append, List.mem_append] at hz
    rcases hz with hz | hz
    · exact block_cells_in_box hf ht hb m z hz
    · have ep : endPose r (rep (b.n m) b.w) (p.shift (m * gx) (m * gy)) =
          (endPose r (rep (b.n 0) b.w) p).shift (m * (gx + b.k * b.ux)) (m * (gy + b.k * b.uy)) := by
        have hsub : Good r f [b] p gx gy := ⟨ht, hl, trivial⟩
        simpa [word, drift, endPose] using endPose_lap [b] hsub m
      rw [ep] at hz
      exact ih hg hbs m z hz

def BlockHitsExtreme (r : Rule) (isY : Bool) (target rate : Int) (b : Block) (p : Pose) (gx gy : Int) : Prop :=
  ∃ l ∈ cells r b.w p,
    let coord := if isY then l.2 else l.1
    let g := if isY then gy else gx
    let u := if isY then b.uy else b.ux
    (coord = target ∧ g = rate) ∨
    (coord + ((b.a : Int) - 1) * u = target ∧ g + (b.k : Int) * u = rate)

def LapHitsExtreme (r : Rule) (isY : Bool) (target rate : Int) : List Block → Pose → Int → Int → Prop
  | [], _, _, _ => False
  | b :: bs, p, gx, gy =>
      BlockHitsExtreme r isY target rate b p gx gy ∨
      LapHitsExtreme r isY target rate bs (endPose r (rep (b.n 0) b.w) p) (gx + b.k * b.ux) (gy + b.k * b.uy)

theorem lap_hits_extreme {r : Rule} {f : Fold} (isY : Bool) (target rate : Int) (bs : List Block) :
    ∀ {p : Pose} {gx gy : Int}, Good r f bs p gx gy → LapHitsExtreme r isY target rate bs p gx gy →
    ∀ m : Nat, ∃ z ∈ cells r (word bs m) (p.shift (m * gx) (m * gy)),
      (if isY then z.2 else z.1) = target + m * rate := by
  induction bs with
  | nil => intro p gx gy _ h; exact False.elim h
  | cons b bs ih =>
    intro p gx gy ⟨ht, hl, hg⟩ hh m
    simp only [word, cells_append]
    rcases hh with ⟨l, hmem, hcase⟩ | hrest
    · rcases hcase with ⟨hc0, hg0⟩ | ⟨hce, hge⟩
      · have hc0lt : 0 < b.n m := by simp only [Block.n]; have := ht.1; omega
        have hz : translate (m * gx) (m * gy) l ∈ cells r (rep (b.n m) b.w) (p.shift (m * gx) (m * gy)) := by
          apply mem_rep r b.w (p.shift (m * gx) (m * gy)) _ 0 (b.n m) hc0lt
          simp only [rep, endPose, cells_shift, List.mem_map]
          exact ⟨l, hmem, rfl⟩
        refine ⟨translate (m * gx) (m * gy) l, List.mem_append_left _ hz, ?_⟩
        cases isY <;> simp only [translate, Bool.false_eq_true, ↓reduceIte] at hc0 hg0 ⊢ <;> subst hg0 <;> omega
      · have hpos : 0 < b.n m := by simp only [Block.n]; have := ht.1; omega
        let c := b.n m - 1
        have hclt : c < b.n m := by omega
        have hz : translate (m * gx + c * b.ux) (m * gy + c * b.uy) l ∈
            cells r (rep (b.n m) b.w) (p.shift (m * gx) (m * gy)) := by
          apply mem_rep r b.w (p.shift (m * gx) (m * gy)) _ c (b.n m) hclt
          rw [endPose_copy ht m c hclt, cells_shift, List.mem_map]
          exact ⟨l, hmem, rfl⟩
        refine ⟨translate (m * gx + c * b.ux) (m * gy + c * b.uy) l, List.mem_append_left _ hz, ?_⟩
        have hcn : (c : Int) = ((b.a : Int) - 1) + (m : Int) * (b.k : Int) := by
          have := ht.1
          simp only [c, Block.n]
          rw [Int.natCast_sub (by omega), Int.natCast_add, Int.natCast_mul, Int.mul_comm (b.k : Int) (m : Int)]
          omega
        cases isY <;> simp only [translate, Bool.false_eq_true, ↓reduceIte] at hce hge ⊢
        · rw [hcn, Int.add_mul, Int.mul_assoc]
          have : (m : Int) * rate = (m : Int) * gx + (m : Int) * ((b.k : Int) * b.ux) := by
            rw [← hge, Int.mul_add]
          omega
        · rw [hcn, Int.add_mul, Int.mul_assoc]
          have : (m : Int) * rate = (m : Int) * gy + (m : Int) * ((b.k : Int) * b.uy) := by
            rw [← hge, Int.mul_add]
          omega
    · have ep : endPose r (rep (b.n m) b.w) (p.shift (m * gx) (m * gy)) =
          (endPose r (rep (b.n 0) b.w) p).shift (m * (gx + b.k * b.ux)) (m * (gy + b.k * b.uy)) := by
        have hsub : Good r f [b] p gx gy := ⟨ht, hl, trivial⟩
        simpa [word, drift, endPose] using endPose_lap [b] hsub m
      obtain ⟨z, hz, hval⟩ := ih hg hrest m
      rw [← ep] at hz
      exact ⟨z, List.mem_append_right _ hz, hval⟩

/-! ## non-periodicity of turns (so no highway ever forms) -/

def Breaks (r : Rule) (bs : List Block) : Prop :=
  ∃ (pre : List Block) (b c : Block) (suf : List Block) (i : Nat)
    (hi1 : i < b.w.length) (hi2 : i < c.w.length),
    bs = pre ++ b :: c :: suf ∧ 1 ≤ b.k ∧ 1 ≤ c.a ∧
    ruleTurn r (b.w[i]'hi1) ≠ ruleTurn r (c.w[i]'hi2) ∧
    ∀ j (hj1 : j < b.w.length) (hj2 : j < c.w.length), j < i →
      ruleTurn r (b.w[j]'hj1) = ruleTurn r (c.w[j]'hj2)

theorem word_append_blocks (a b : List Block) (m : Nat) : word (a ++ b) m = word a m ++ word b m := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [word, ih, List.append_assoc]

theorem getElem_rep (w : List Color) (hw : 0 < w.length) (n i : Nat) (hi : i < n * w.length) :
    (rep n w)[i]'(by rw [rep_len]; exact hi) = w[i % w.length]'(Nat.mod_lt _ hw) := by
  induction n with
  | zero => simp at hi
  | succ n ih =>
    simp only [rep]
    by_cases h : i < n * w.length
    · rw [List.getElem_append_left (by rw [rep_len]; exact h)]
      exact ih h
    · rw [List.getElem_append_right (by rw [rep_len]; omega)]
      have heq : i - (rep n w).length = i % w.length := by
        rw [rep_len]
        have hlt : i - n * w.length < w.length := by rw [Nat.succ_mul] at hi; omega
        have hsum : i = (i - n * w.length) + n * w.length := by omega
        conv => rhs; rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      simp only [heq]

theorem never_periodic' {r : Rule} {f : Fold} {bs : List Block} {p0 : Pose} {gx gy : Int} {B0 : Grid} {Vis : Int × Int → Prop}
    (h : Valid r f bs p0 gx gy B0 Vis) (hq : Breaks r bs) (Q : Nat) (hQ : 0 < Q) :
    ¬ ∃ T, ∀ t, T ≤ t → turn r ⟨B0, p0⟩ (t + Q) = turn r ⟨B0, p0⟩ t := by
  rintro ⟨T, hT⟩
  obtain ⟨pre, b, c, suf, i, hi1, hi2, rfl, hk, ha, hdiff, hpref⟩ := hq
  have hv : 0 < b.w.length := by omega
  let v := b.w.length
  have hlen_pos : ∀ k : Nat, 1 ≤ (word (pre ++ b :: c :: suf) k).length := by
    intro k
    rw [word_append_blocks]
    simp only [word, List.length_append, rep_len, Block.n]
    have h1 : 1 ≤ (c.a + c.k * k) * c.w.length := Nat.mul_pos (by omega) (by omega)
    omega
  have hlap_ge : ∀ k : Nat, k ≤ lapStart (pre ++ b :: c :: suf) k := by
    intro k
    induction k with
    | zero => simp [lapStart]
    | succ k ih =>
      simp only [lapStart]
      have := hlen_pos k
      omega
  let m := T + Q + 2
  have hm_lap : T ≤ lapStart (pre ++ b :: c :: suf) m := by
    have := hlap_ge m; omega
  have hrm := cycle_reads h m
  obtain ⟨hp_m, _⟩ := all_laps h m
  have hturn_m : ∀ k (hk' : k < (word (pre ++ b :: c :: suf) m).length),
      turn r ⟨B0, p0⟩ (lapStart (pre ++ b :: c :: suf) m + k) =
      ruleTurn r (word (pre ++ b :: c :: suf) m)[k] := by
    intro k hk'
    have hst : run r (lapStart (pre ++ b :: c :: suf) m) ⟨B0, p0⟩ =
        ⟨(run r (lapStart (pre ++ b :: c :: suf) m) ⟨B0, p0⟩).grid, p0.shift (m * gx) (m * gy)⟩ := by
      cases hs : run r (lapStart (pre ++ b :: c :: suf) m) ⟨B0, p0⟩ with
      | mk Bm pm => simp only [hs] at hp_m; simp [hp_m]
    have := (run_of_reads r _ _ _ hrm).2.1 k hk'
    simp only [turn, run_add] at this ⊢
    rw [hst]; exact this
  let off := (word pre m).length
  let nb := b.n m
  have hnb : Q + 2 ≤ nb := by
    simp only [nb, Block.n]
    have : m ≤ b.k * m := Nat.le_mul_of_pos_left m hk
    omega
  let n' := nb - 1
  have hn'1 : n' + 1 = nb := by omega
  have hQv : Q ≤ n' * v := by
    have : n' ≤ n' * v := Nat.le_mul_of_pos_right n' hv
    omega
  have hcn : 1 ≤ c.n m := by simp only [Block.n]; omega
  have hcn_len : c.w.length ≤ c.n m * c.w.length := Nat.le_mul_of_pos_left _ hcn
  have hw_eq : word (pre ++ b :: c :: suf) m =
      word pre m ++ (rep nb b.w ++ (rep (c.n m) c.w ++ word suf m)) := by
    rw [word_append_blocks]; rfl
  have elem_b : ∀ k (hk' : k < nb * v),
      ∃ hlt : off + k < (word (pre ++ b :: c :: suf) m).length,
        (word (pre ++ b :: c :: suf) m)[off + k]'hlt = b.w[k % v]'(Nat.mod_lt _ hv) := by
    intro k hk'
    have hlt : off + k < (word (pre ++ b :: c :: suf) m).length := by
      rw [hw_eq]; simp only [List.length_append, rep_len, off]; simp only [v] at hk'; omega
    refine ⟨hlt, ?_⟩
    have h1 : (word (pre ++ b :: c :: suf) m)[off + k]'hlt =
        (rep nb b.w ++ (rep (c.n m) c.w ++ word suf m))[k]'(by
          simp only [List.length_append, rep_len]; simp only [v] at hk'; omega) := by
      simp only [hw_eq]
      rw [List.getElem_append_right (by simp only [off]; omega)]
      simp only [off, Nat.add_sub_cancel_left]
    rw [h1, List.getElem_append_left (by rw [rep_len]; exact hk')]
    exact getElem_rep b.w hv nb k hk'
  have elem_c : ∀ j (hj : j < c.w.length),
      ∃ hlt : off + (nb * v + j) < (word (pre ++ b :: c :: suf) m).length,
        (word (pre ++ b :: c :: suf) m)[off + (nb * v + j)]'hlt = c.w[j]'hj := by
    intro j hj
    have hlt : off + (nb * v + j) < (word (pre ++ b :: c :: suf) m).length := by
      rw [hw_eq]; simp only [List.length_append, rep_len, off, v]; omega
    refine ⟨hlt, ?_⟩
    have h1 : (word (pre ++ b :: c :: suf) m)[off + (nb * v + j)]'hlt =
        (rep nb b.w ++ (rep (c.n m) c.w ++ word suf m))[nb * v + j]'(by
          simp only [List.length_append, rep_len, v]; omega) := by
      simp only [hw_eq]
      rw [List.getElem_append_right (by simp only [off]; omega)]
      simp only [off, Nat.add_sub_cancel_left]
    rw [h1, List.getElem_append_right (by rw [rep_len]; simp only [v]; omega)]
    have hsub : nb * v + j - (rep nb b.w).length = j := by rw [rep_len]; simp only [v]; omega
    simp only [hsub]
    rw [List.getElem_append_left (by rw [rep_len]; omega)]
    have hget := getElem_rep c.w (by omega) (c.n m) j (by omega)
    simpa [Nat.mod_eq_of_lt hj] using hget
  obtain ⟨hlt1, he1⟩ := elem_c i hi2
  have hn'i_lt : n' * v + i < nb * v := by
    have : nb * v = n' * v + v := by rw [← hn'1, Nat.succ_mul]
    omega
  obtain ⟨hlt2, he2⟩ := elem_b (n' * v + i) hn'i_lt
  have hmod_i : (n' * v + i) % v = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi1]
  have ht1_val : turn r ⟨B0, p0⟩ (lapStart (pre ++ b :: c :: suf) m + (off + (nb * v + i))) = ruleTurn r (c.w[i]'hi2) := by
    rw [hturn_m _ hlt1, he1]
  have ht2_val : turn r ⟨B0, p0⟩ (lapStart (pre ++ b :: c :: suf) m + (off + (n' * v + i))) = ruleTurn r (b.w[i]'hi1) := by
    rw [hturn_m _ hlt2, he2]
    simp only [hmod_i]
  have p1 := hT (lapStart (pre ++ b :: c :: suf) m + (off + (nb * v + i - Q))) (by omega)
  have p2 := hT (lapStart (pre ++ b :: c :: suf) m + (off + (n' * v + i - Q))) (by omega)
  have e1 : lapStart (pre ++ b :: c :: suf) m + (off + (nb * v + i - Q)) + Q =
      lapStart (pre ++ b :: c :: suf) m + (off + (nb * v + i)) := by omega
  have e2 : lapStart (pre ++ b :: c :: suf) m + (off + (n' * v + i - Q)) + Q =
      lapStart (pre ++ b :: c :: suf) m + (off + (n' * v + i)) := by omega
  rw [e1] at p1
  rw [e2] at p2
  have hsame : turn r ⟨B0, p0⟩ (lapStart (pre ++ b :: c :: suf) m + (off + (nb * v + i - Q))) =
      turn r ⟨B0, p0⟩ (lapStart (pre ++ b :: c :: suf) m + (off + (n' * v + i - Q))) := by
    by_cases hqi : Q ≤ i
    · have x1 : nb * v + i - Q = nb * v + (i - Q) := by omega
      have x2 : n' * v + i - Q = n' * v + (i - Q) := by omega
      obtain ⟨hl1, hv1⟩ := elem_c (i - Q) (by omega)
      obtain ⟨hl2, hv2⟩ := elem_b (n' * v + (i - Q)) (by
        have hnbv : nb * v = n' * v + v := by rw [← hn'1, Nat.succ_mul]
        have : i < v := hi1
        omega)
      rw [x1, x2, hturn_m _ hl1, hturn_m _ hl2, hv1, hv2]
      have hmod' : (n' * v + (i - Q)) % v = i - Q := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      simp only [hmod']
      exact (hpref (i - Q) (by omega) (by omega) (by omega)).symm
    · have hnb_sub : nb * v + i - Q < nb * v := by omega
      have hn'_sub : n' * v + i - Q < nb * v := by omega
      obtain ⟨hl1, hv1⟩ := elem_b (nb * v + i - Q) hnb_sub
      obtain ⟨hl2, hv2⟩ := elem_b (n' * v + i - Q) hn'_sub
      rw [hturn_m _ hl1, hturn_m _ hl2, hv1, hv2]
      have hstep_v : nb * v + i - Q = (n' * v + i - Q) + v := by
        have : nb * v = n' * v + v := by rw [← hn'1, Nat.succ_mul]
        omega
      have hmod' : (nb * v + i - Q) % v = (n' * v + i - Q) % v := by
        rw [hstep_v, Nat.add_mod_right]
      simp only [hmod']
  apply hdiff
  rw [← ht2_val, ← ht1_val, p1, p2, hsame]

theorem never_periodic {r : Rule} {f : Fold} {bs : List Block} {p0 : Pose} {gx gy : Int} {B0 : Grid} {Vis : Int × Int → Prop}
    (h : Valid r f bs p0 gx gy B0 Vis) (hq : Breaks r bs) (s : State) (T0 : Nat)
    (hs : run r T0 s = ⟨B0, p0⟩) (Q : Nat) (hQ : 0 < Q) :
    ¬ ∃ T, ∀ t, T ≤ t → turn r s (t + Q) = turn r s t := by
  rintro ⟨T, hT⟩
  apply never_periodic' h hq Q hQ
  refine ⟨T, fun t ht => ?_⟩
  have := hT (T0 + t) (by omega)
  simpa only [turn, Nat.add_assoc, run_add r T0, hs] using this


/-!
Part 5: the finite-grid checker (`2` bits per cell packed in one `Nat`, box `[-half, half)²`).
-/

def inside (half : Nat) (x y : Int) : Prop :=
  (-(half : Int) ≤ x ∧ x < (half : Int)) ∧ (-(half : Int) ≤ y ∧ y < (half : Int))

instance (half : Nat) (x y : Int) : Decidable (inside half x y) := by unfold inside; infer_instance

def idx (half : Nat) (x y : Int) : Nat :=
  (x + (half : Int)).toNat + (2 * half) * (y + (half : Int)).toNat

/-- Colour stored at cell index `i` (bits `2*i` and `2*i + 1` of `N`). -/
def colorAt (N i : Nat) : Color :=
  match N.testBit (2 * i), N.testBit (2 * i + 1) with
  | false, false => .c0
  | true,  false => .c1
  | false, true  => .c2
  | true,  true  => .c3

def cellCode (N i : Nat) : Nat := Nat.land (Nat.shiftRight N (Nat.mul 2 i)) 3

theorem colorAt_eq_fromNat (N i : Nat) : colorAt N i = Color.fromNat (cellCode N i) := by
  have h4 : cellCode N i = (N >>> (2 * i)) % 4 := by
    unfold cellCode
    have := Nat.and_two_pow_sub_one_eq_mod (N >>> (2 * i)) 2
    simpa using this
  have h0 : N.testBit (2 * i) = decide (cellCode N i % 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, h4]
    have : (N >>> (2 * i)) % 4 % 2 = (N >>> (2 * i)) % 2 := by omega
    rw [this]
  have h1 : N.testBit (2 * i + 1) = decide (cellCode N i / 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, h4]
    have hs : N >>> (2 * i + 1) = (N >>> (2 * i)) / 2 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.div_div_eq_div_mul]
    rw [hs]
    have : ((N >>> (2 * i)) / 2) % 2 = ((N >>> (2 * i)) % 4) / 2 := by omega
    rw [this]
  have hlt : cellCode N i < 4 := by rw [h4]; exact Nat.mod_lt _ (by decide)
  unfold colorAt Color.fromNat
  rw [h0, h1, Nat.mod_eq_of_lt hlt]
  generalize cellCode N i = v at hlt ⊢
  match v, hlt with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

/-- The packed natural number `N` describes grid `B` on `[-half, half)²` (and `c0` outside). -/
def Describes (half : Nat) (N : Nat) (B : Grid) : Prop :=
  (∀ x y, inside half x y → B x y = colorAt N (idx half x y)) ∧
  (∀ x y, ¬ inside half x y → B x y = .c0)

private theorem div_mod_inj {W a b c d : Nat} (ha : a < W) (hc : c < W) (heq : a + W * b = c + W * d) :
    a = c ∧ b = d := by
  have hW : 0 < W := by omega
  have hmod : (a + W * b) % W = (c + W * d) % W := by rw [heq]
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at hmod
  subst hmod
  have hmul : W * b = W * d := by omega
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hW hmul⟩

theorem idx_inj {half : Nat} {x y a b : Int} (h : inside half x y) (h' : inside half a b) :
    idx half x y = idx half a b ↔ x = a ∧ y = b := by
  unfold inside at h h'; unfold idx
  constructor
  · intro e
    have ⟨e1, e2⟩ := div_mod_inj (W := 2 * half) (by omega) (by omega) e
    omega
  · rintro ⟨rfl, rfl⟩; rfl

/-- XOR mask (1 or 3) to increment a 2-bit colour `c` modulo 4. -/
def incMask (c : Nat) : Nat := bif Nat.beq (Nat.land c 1) 0 then 1 else 3

private theorem testBit_lt4_ge2 (v k : Nat) (hv : v < 4) (hk : 2 ≤ k) : v.testBit k = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h4 : 4 ≤ 2 ^ k := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    simpa using this
  have hdiv : v / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
  simp [hdiv]

private theorem testBit_one_ge1 (k : Nat) (hk : 1 ≤ k) : (1 : Nat).testBit k = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h2 : 2 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    simpa using this
  have hdiv : 1 / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
  simp [hdiv]

theorem testBit_shiftLeft_mask (m sh j : Nat) (hm : m = 1 ∨ m = 3) :
    (m <<< sh).testBit j =
      if j = sh then true
      else if j = sh + 1 then decide (m = 3)
      else false := by
  rw [Nat.testBit_shiftLeft]
  by_cases hge : sh ≤ j
  · simp only [decide_eq_true hge, Bool.true_and]
    rcases hm with rfl | rfl
    · by_cases h0 : j = sh
      · subst h0; simp
      · have h1 : (1 : Nat).testBit (j - sh) = false := testBit_one_ge1 (j - sh) (by omega)
        by_cases h2 : j = sh + 1
        · subst h2; simp [h0]; decide
        · simp [h0, h2, h1]
    · by_cases h0 : j = sh
      · subst h0; simp
      · by_cases h2 : j = sh + 1
        · subst h2; have hsub : sh + 1 - sh = 1 := by omega
          simp [h0, hsub]
          decide
        · have h1 : (3 : Nat).testBit (j - sh) = false := testBit_lt4_ge2 3 (j - sh) (by decide) (by omega)
          simp [h0, h2, h1]
  · have h1 : j ≠ sh := by omega
    have h2 : j ≠ sh + 1 := by omega
    simp [decide_eq_false hge, h1, h2]

theorem describes_inc {half N : Nat} {B : Grid} (h : Describes half N B) {a b : Int} (hd : inside half a b) :
    Describes half (Nat.xor N (Nat.shiftLeft (incMask (cellCode N (idx half a b))) (Nat.mul 2 (idx half a b))))
      (incCell B a b) := by
  let i := idx half a b
  let m := incMask (cellCode N i)
  have hm : m = 1 ∨ m = 3 := by
    unfold m incMask
    cases Nat.beq (Nat.land (cellCode N i) 1) 0 <;> simp
  constructor
  · intro x y hxy
    unfold incCell
    by_cases e : x = a ∧ y = b
    · obtain ⟨rfl, rfl⟩ := e
      simp only [and_self, ↓reduceIte, h.1 _ _ hd]
      have hb0 : (Nat.xor N (Nat.shiftLeft m (Nat.mul 2 i))).testBit (2 * i) = !(N.testBit (2 * i)) := by
        change (N ^^^ (m <<< (2 * i))).testBit (2 * i) = _
        rw [Nat.testBit_xor, testBit_shiftLeft_mask m (2 * i) (2 * i) hm]
        simp
      have hb1 : (Nat.xor N (Nat.shiftLeft m (Nat.mul 2 i))).testBit (2 * i + 1) =
          (N.testBit (2 * i + 1) ^^ decide (m = 3)) := by
        change (N ^^^ (m <<< (2 * i))).testBit (2 * i + 1) = _
        rw [Nat.testBit_xor, testBit_shiftLeft_mask m (2 * i) (2 * i + 1) hm]
        have hne : 2 * i + 1 ≠ 2 * i := by omega
        simp [hne]
      have hm3 : decide (m = 3) = N.testBit (2 * i) := by
        have hbit : N.testBit (2 * i) = !Nat.beq (Nat.land (cellCode N i) 1) 0 := by
          rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
          unfold cellCode
          change decide ((N >>> (2 * i)) % 2 = 1) = !Nat.beq (((N >>> (2 * i)) &&& 3) &&& 1) 0
          have h1 : ((N >>> (2 * i)) &&& 3) &&& 1 = (N >>> (2 * i)) % 2 := by
            have ha := Nat.and_two_pow_sub_one_eq_mod (N >>> (2 * i)) 2
            have hb := Nat.and_two_pow_sub_one_eq_mod ((N >>> (2 * i)) % 4) 1
            have h4 : (N >>> (2 * i)) &&& 3 = (N >>> (2 * i)) % 4 := by simpa using ha
            rw [h4]
            have h2 : ((N >>> (2 * i)) % 4) &&& 1 = ((N >>> (2 * i)) % 4) % 2 := by simp [hb]
            rw [h2]; omega
          rw [h1]
          have hlt : (N >>> (2 * i)) % 2 < 2 := Nat.mod_lt _ (by decide)
          generalize (N >>> (2 * i)) % 2 = bit at hlt ⊢
          match bit, hlt with | 0, _ => rfl | 1, _ => rfl
        unfold m incMask
        rw [hbit]
        cases Nat.beq (Nat.land (cellCode N i) 1) 0 <;> rfl
      unfold colorAt
      change _ = match (Nat.xor N (Nat.shiftLeft m (Nat.mul 2 i))).testBit (2 * i),
                       (Nat.xor N (Nat.shiftLeft m (Nat.mul 2 i))).testBit (2 * i + 1) with | _, _ => _
      rw [hb0, hb1, hm3]
      cases N.testBit (2 * i) <;> cases N.testBit (2 * i + 1) <;> rfl
    · simp only [e, ↓reduceIte, h.1 _ _ hxy]
      have hne : idx half x y ≠ i := fun h' => e ((idx_inj hxy hd).mp h')
      have hb0 : (Nat.xor N (Nat.shiftLeft m (Nat.mul 2 i))).testBit (2 * idx half x y) =
          N.testBit (2 * idx half x y) := by
        change (N ^^^ (m <<< (2 * i))).testBit (2 * idx half x y) = _
        rw [Nat.testBit_xor, testBit_shiftLeft_mask m (2 * i) (2 * idx half x y) hm]
        have h1 : 2 * idx half x y ≠ 2 * i := by omega
        have h2 : 2 * idx half x y ≠ 2 * i + 1 := by omega
        simp [h1, h2]
      have hb1 : (Nat.xor N (Nat.shiftLeft m (Nat.mul 2 i))).testBit (2 * idx half x y + 1) =
          N.testBit (2 * idx half x y + 1) := by
        change (N ^^^ (m <<< (2 * i))).testBit (2 * idx half x y + 1) = _
        rw [Nat.testBit_xor, testBit_shiftLeft_mask m (2 * i) (2 * idx half x y + 1) hm]
        have h1 : 2 * idx half x y + 1 ≠ 2 * i := by omega
        have h2 : 2 * idx half x y + 1 ≠ 2 * i + 1 := by omega
        have h3 : 2 * idx half x y ≠ 2 * i := by omega
        simp [h1, h2, h3]
      unfold colorAt
      rw [hb0, hb1]
  · intro x y hxy
    unfold incCell
    have : ¬ (x = a ∧ y = b) := by rintro ⟨rfl, rfl⟩; exact hxy hd
    simp [this, h.2 x y hxy]

/-! ## fast kernel simulator -/

def force {α : Type} (n : Nat) (k : Nat → α) : α :=
  Nat.casesOn n (k 0) (fun n' => k (Nat.succ n'))

theorem force_eq {α : Type} (n : Nat) (k : Nat → α) : force n k = k n := by cases n <;> rfl

structure Sim where
  N : Nat
  X : Nat
  Y : Nat
  D : Nat

def turnCode : Rule → Nat → Bool
  | .LRRR, c => Nat.beq c 0
  | .RLRR, c => Nat.beq c 1

theorem turnCode_eq (r : Rule) (N i : Nat) : turnCode r (cellCode N i) = ruleTurn r (colorAt N i) := by
  rw [colorAt_eq_fromNat]
  have hlt : cellCode N i < 4 := by
    unfold cellCode
    have := Nat.and_two_pow_sub_one_eq_mod (N >>> (2 * i)) 2
    have h4 : (N >>> (2 * i)) &&& 3 = (N >>> (2 * i)) % 4 := by simpa using this
    change ((N >>> (2 * i)) &&& 3) < 4
    rw [h4]; exact Nat.mod_lt _ (by decide)
  generalize cellCode N i = v at hlt ⊢
  cases r <;> (match v, hlt with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl)

def rotate (D : Nat) (isL : Bool) : Nat :=
  match D with
  | 0 => bif isL then 3 else 1
  | 1 => bif isL then 0 else 2
  | 2 => bif isL then 1 else 3
  | _ => bif isL then 2 else 0

def advance (N X Y D : Nat) : Sim :=
  match D with
  | 0 => force (Nat.succ Y) fun Y' => ⟨N, X, Y', 0⟩
  | 1 => force (Nat.succ X) fun X' => ⟨N, X', Y, 1⟩
  | 2 => force (Nat.pred Y) fun Y' => ⟨N, X, Y', 2⟩
  | _ => force (Nat.pred X) fun X' => ⟨N, X', Y, 3⟩

def fits (half X Y : Nat) : Bool :=
  Nat.ble 1 X && (Nat.ble X (2 * half - 2) &&
  (Nat.ble 1 Y && Nat.ble Y (2 * half - 2)))

def stepSim (r : Rule) (half : Nat) (e : Sim) : Option Sim :=
  bif fits half e.X e.Y then
    force (Nat.add e.X (Nat.mul (Nat.mul 2 half) e.Y)) fun i =>
    force (Nat.mul 2 i) fun sh =>
    force (Nat.land (Nat.shiftRight e.N sh) 3) fun c =>
    force (Nat.xor e.N (Nat.shiftLeft (incMask c) sh)) fun N' =>
    some (advance N' e.X e.Y (rotate e.D (turnCode r c)))
  else none

def dirx : Nat → Int | 0 => 0 | 1 => 1 | 2 => 0 | _ => -1
def diry : Nat → Int | 0 => 1 | 1 => 0 | 2 => -1 | _ => 0

structure Tracks (half : Nat) (e : Sim) (B : Grid) (p : Pose) : Prop where
  grid : Describes half e.N B
  px : p.x = (e.X : Int) - (half : Int)
  py : p.y = (e.Y : Int) - (half : Int)
  dx : p.dx = dirx e.D
  dy : p.dy = diry e.D
  hD : e.D < 4
  hX : e.X < 2 * half
  hY : e.Y < 2 * half

theorem fits_iff {half X Y : Nat} (h : fits half X Y = true) :
    1 ≤ X ∧ X + 2 ≤ 2 * half ∧ 1 ≤ Y ∧ Y + 2 ≤ 2 * half := by
  simp only [fits, Bool.and_eq_true, Nat.ble_eq] at h; omega

theorem tracks_color {half : Nat} {e : Sim} {B : Grid} {p : Pose} (h : Tracks half e B p) :
    inside half p.x p.y ∧ idx half p.x p.y = e.X + (2 * half) * e.Y ∧
    B p.x p.y = colorAt e.N (e.X + (2 * half) * e.Y) := by
  have hd : inside half p.x p.y := by
    have := h.hX; have := h.hY; rw [h.px, h.py]; unfold inside; omega
  have hi : idx half p.x p.y = e.X + (2 * half) * e.Y := by
    unfold idx; rw [h.px, h.py]
    have hx : ((e.X : Int) - (half : Int) + (half : Int)).toNat = e.X := by omega
    have hy : ((e.Y : Int) - (half : Int) + (half : Int)).toNat = e.Y := by omega
    rw [hx, hy]
  exact ⟨hd, hi, by rw [← hi, h.grid.1 _ _ hd]⟩

theorem advance_ok {half : Nat} {e : Sim} {B : Grid} {p : Pose} (h : Tracks half e B p)
    (hc : fits half e.X e.Y = true) (isL : Bool) :
    Tracks half
      (advance (Nat.xor e.N (Nat.shiftLeft (incMask (cellCode e.N (e.X + (2 * half) * e.Y)))
        (Nat.mul 2 (e.X + (2 * half) * e.Y)))) e.X e.Y (rotate e.D isL))
      (incCell B p.x p.y) (mv p isL) := by
  obtain ⟨c1, c2, c3, c4⟩ := fits_iff hc
  obtain ⟨hd, hi, _⟩ := tracks_color h
  have hR := describes_inc h.grid hd
  rw [hi] at hR
  obtain ⟨N, X, Y, D⟩ := e
  obtain ⟨x, y, dx, dy⟩ := p
  have h1 := h.px; have h2 := h.py; have h3 := h.dx; have h4 := h.dy; have h5 := h.hD
  simp only at h1 h2 h3 h4 h5 c1 c2 c3 c4 hR ⊢
  have hD : D = 0 ∨ D = 1 ∨ D = 2 ∨ D = 3 := by omega
  rcases hD with rfl | rfl | rfl | rfl <;> cases isL <;> simp only [dirx, diry] at h3 h4 <;> subst h3 <;> subst h4 <;>
    simp only [rotate, cond, advance, force_eq, mv] <;>
    exact ⟨hR, by simp only [Bool.false_eq_true, if_true, if_false, Nat.succ_eq_add_one, Nat.pred_eq_sub_one]; omega,
      by simp only [Bool.false_eq_true, if_true, if_false, Nat.succ_eq_add_one, Nat.pred_eq_sub_one]; omega,
      by simp [dirx], by simp [diry], by simp, by simp; omega, by simp; omega⟩

theorem stepSim_ok {r : Rule} {half : Nat} {e e' : Sim} {s : State}
    (h : Tracks half e s.grid s.pose) (hu : stepSim r half e = some e') :
    Tracks half e' (step r s).grid (step r s).pose := by
  unfold stepSim at hu
  by_cases hc : fits half e.X e.Y = true
  · simp only [hc, cond_true, force_eq, Option.some.injEq] at hu
    obtain ⟨_, _, hcol⟩ := tracks_color h
    have hturn : turnCode r (cellCode e.N (e.X + (2 * half) * e.Y)) = ruleTurn r (sees s) := by
      unfold sees; rw [hcol, turnCode_eq]
    have hav := advance_ok h hc (ruleTurn r (sees s))
    rw [← hturn] at hav
    subst hu
    unfold step
    rw [← hturn]
    exact hav
  · simp [hc] at hu

def runPow (r : Rule) (half : Nat) : Nat → Sim → Option Sim
  | 0, e => stepSim r half e
  | l + 1, e => (runPow r half l e).bind (runPow r half l)

def runSum (r : Rule) (half : Nat) : List Nat → Sim → Option Sim
  | [], e => some e
  | l :: ls, e => (runPow r half l e).bind (runSum r half ls)

def total : List Nat → Nat
  | [] => 0
  | l :: ls => 2 ^ l + total ls

theorem runPow_ok (r : Rule) (half l : Nat) :
    ∀ {e e' : Sim} {s : State}, Tracks half e s.grid s.pose → runPow r half l e = some e' →
      Tracks half e' (run r (2 ^ l) s).grid (run r (2 ^ l) s).pose := by
  induction l with
  | zero => intro e e' s h hu; exact stepSim_ok h hu
  | succ l ih =>
    intro e e' s h hu
    simp only [runPow, Option.bind_eq_some_iff] at hu
    obtain ⟨e1, h1, h2⟩ := hu
    have := ih (ih h h1) h2
    rw [Nat.pow_succ, Nat.mul_two, run_add]
    exact this

theorem runSum_ok (r : Rule) (half : Nat) (ls : List Nat) :
    ∀ {e e' : Sim} {s : State}, Tracks half e s.grid s.pose → runSum r half ls e = some e' →
      Tracks half e' (run r (total ls) s).grid (run r (total ls) s).pose := by
  induction ls with
  | nil => intro e e' s h hu; simp only [runSum, Option.some.injEq] at hu; subst hu; exact h
  | cons l ls ih =>
    intro e e' s h hu
    simp only [runSum, Option.bind_eq_some_iff] at hu
    obtain ⟨e1, h1, h2⟩ := hu
    have := ih (runPow_ok r half l h h1) h2
    rw [total, run_add]
    exact this


/-!
Part 6: reading cycle 0 while recording visited squares, and checking leftover squares.
-/

def Seen (half V : Nat) (z : Int × Int) : Prop :=
  inside half z.1 z.2 ∧ V.testBit (idx half z.1 z.2) = true

theorem seen_lor {half V a : Nat} {z : Int × Int} (h : Seen half V z) : Seen half (Nat.lor V a) z :=
  ⟨h.1, by show (V ||| a).testBit _ = true; rw [Nat.testBit_or, h.2]; rfl⟩

theorem seen_new {half V : Nat} {x y : Int} (hd : inside half x y) :
    Seen half (Nat.lor V (Nat.shiftLeft 1 (idx half x y))) (x, y) :=
  ⟨hd, by show (V ||| (1 <<< idx half x y)).testBit (idx half x y) = true
          rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow_self]; simp⟩

structure Reader where
  e : Sim
  V : Nat

def letter (r : Rule) (half : Nat) (col : Color) (g : Reader) : Option Reader :=
  bif fits half g.e.X g.e.Y then
    force (Nat.add g.e.X (Nat.mul (Nat.mul 2 half) g.e.Y)) fun i =>
    force (Nat.mul 2 i) fun sh =>
    force (Nat.land (Nat.shiftRight g.e.N sh) 3) fun c =>
    bif Nat.beq c col.toNat then
      force (Nat.xor g.e.N (Nat.shiftLeft (incMask c) sh)) fun N' =>
      force (Nat.lor g.V (Nat.shiftLeft 1 i)) fun V' =>
      some ⟨advance N' g.e.X g.e.Y (rotate g.e.D (ruleTurn r col)), V'⟩
    else none
  else none

def readWord (r : Rule) (half : Nat) : List Color → Reader → Option Reader
  | [], g => some g
  | h :: t, g => (letter r half h g).bind (readWord r half t)

def readRep (r : Rule) (half : Nat) : Nat → List Color → Reader → Option Reader
  | 0, _, g => some g
  | n + 1, w, g => (readRep r half n w g).bind (readWord r half w)

def readBlocks (r : Rule) (half : Nat) : List Block → Reader → Option Reader
  | [], g => some g
  | b :: bs, g => (readRep r half (b.n 0) b.w g).bind (readBlocks r half bs)

structure DidRead (r : Rule) (half : Nat) (w : List Color) (B : Grid) (p : Pose) (g g' : Reader) : Prop where
  reads : Reads r w B p
  tracks : Tracks half g'.e (advances B (cells r w p)) (endPose r w p)
  mono : ∀ z, Seen half g.V z → Seen half g'.V z
  fresh : ∀ z ∈ cells r w p, Seen half g'.V z

theorem letter_ok {r : Rule} {half : Nat} {col : Color} {g g' : Reader} {B : Grid} {p : Pose}
    (hr : Tracks half g.e B p) (hu : letter r half col g = some g') :
    B p.x p.y = col ∧ Tracks half g'.e (incCell B p.x p.y) (mv p (ruleTurn r col)) ∧
    (∀ z, Seen half g.V z → Seen half g'.V z) ∧ Seen half g'.V (p.x, p.y) := by
  unfold letter at hu
  by_cases hc : fits half g.e.X g.e.Y = true
  · simp only [hc, cond_true, force_eq] at hu
    obtain ⟨hd, hi, hb⟩ := tracks_color hr
    let i := g.e.X + (2 * half) * g.e.Y
    change (bif Nat.beq (cellCode g.e.N i) col.toNat then _ else none) = some g' at hu
    by_cases hbeq : Nat.beq (cellCode g.e.N i) col.toNat = true
    · rw [hbeq, cond_true, Option.some.injEq] at hu
      have hce : cellCode g.e.N i = col.toNat := Nat.beq_eq.mp hbeq
      have hcol : colorAt g.e.N i = col := by
        rw [colorAt_eq_fromNat, hce, Color.fromNat_toNat]
      have hav := advance_ok hr hc (ruleTurn r col)
      subst hu
      refine ⟨by rw [hb, hcol], hav, fun z hz => seen_lor hz, ?_⟩
      have := seen_new (half := half) (V := g.V) hd
      rw [hi] at this
      exact this
    · have hf : Nat.beq (cellCode g.e.N i) col.toNat = false := by
        cases h : Nat.beq (cellCode g.e.N i) col.toNat <;> simp_all
      rw [hf] at hu; cases hu
  · simp [hc] at hu

theorem readWord_ok (r : Rule) (half : Nat) (w : List Color) :
    ∀ {g g' : Reader} {B : Grid} {p : Pose},
      Tracks half g.e B p → readWord r half w g = some g' → DidRead r half w B p g g' := by
  induction w with
  | nil =>
    intro g g' B p hr hu
    simp only [readWord, Option.some.injEq] at hu
    subst hu
    exact ⟨trivial, by rw [cells, advances_nil]; exact hr, fun _ h => h, by simp [cells]⟩
  | cons h t ih =>
    intro g g' B p hr hu
    simp only [readWord, Option.bind_eq_some_iff] at hu
    obtain ⟨g1, h1, h2⟩ := hu
    obtain ⟨a1, a2, a3, a4⟩ := letter_ok hr h1
    have b := ih a2 h2
    refine ⟨⟨a1, b.reads⟩, ?_, fun z hz => b.mono z (a3 z hz), ?_⟩
    · have := b.tracks
      have e := advances_cons B (p.x, p.y) (cells r t (mv p (ruleTurn r h)))
      simp only at e
      rw [e] at this
      exact this
    · intro z hz
      simp only [cells, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact b.mono _ a4
      · exact b.fresh z hz

theorem DidRead.append {r : Rule} {half : Nat} {a b : List Color} {B : Grid} {p : Pose} {g g1 g2 : Reader}
    (h1 : DidRead r half a B p g g1) (h2 : DidRead r half b (advances B (cells r a p)) (endPose r a p) g1 g2) :
    DidRead r half (a ++ b) B p g g2 := by
  refine ⟨(reads_append r _ _ _ _).mpr ⟨h1.reads, h2.reads⟩, ?_, fun z hz => h2.mono z (h1.mono z hz), ?_⟩
  · rw [cells_append, ← advances_append, endPose_append]; exact h2.tracks
  · intro z hz
    rw [cells_append, List.mem_append] at hz
    rcases hz with hz | hz
    · exact h2.mono z (h1.fresh z hz)
    · exact h2.fresh z hz

theorem DidRead.nil' {r : Rule} {half : Nat} {B : Grid} {p : Pose} {g : Reader} (hr : Tracks half g.e B p) :
    DidRead r half [] B p g g :=
  ⟨trivial, by rw [cells, advances_nil]; exact hr, fun _ h => h, by simp [cells]⟩

theorem readRep_ok (r : Rule) (half : Nat) (w : List Color) (n : Nat) :
    ∀ {g g' : Reader} {B : Grid} {p : Pose},
      Tracks half g.e B p → readRep r half n w g = some g' → DidRead r half (rep n w) B p g g' := by
  induction n with
  | zero => intro g g' B p hr hu; simp only [readRep, Option.some.injEq] at hu; subst hu; exact DidRead.nil' hr
  | succ n ih =>
    intro g g' B p hr hu
    simp only [readRep, Option.bind_eq_some_iff] at hu
    obtain ⟨g1, h1, h2⟩ := hu
    have a := ih hr h1
    exact a.append (readWord_ok r half w a.tracks h2)

theorem readBlocks_ok (r : Rule) (half : Nat) (bs : List Block) :
    ∀ {g g' : Reader} {B : Grid} {p : Pose},
      Tracks half g.e B p → readBlocks r half bs g = some g' → DidRead r half (word bs 0) B p g g' := by
  induction bs with
  | nil => intro g g' B p hr hu; simp only [readBlocks, Option.some.injEq] at hu; subst hu; exact DidRead.nil' hr
  | cons b bs ih =>
    intro g g' B p hr hu
    simp only [readBlocks, Option.bind_eq_some_iff] at hu
    obtain ⟨g1, h1, h2⟩ := hu
    have a := readRep_ok r half b.w (b.n 0) hr h1
    exact a.append (ih a.tracks h2)

/-! ## leftover squares and dead-zone strip invariance -/

def bitAt (N i : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight N i) 1) 1

theorem bitAt_eq (N i : Nat) : bitAt N i = N.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
  unfold bitAt
  have h1 : (N >>> i) &&& 1 = (N >>> i) % 2 := by
    have := Nat.and_two_pow_sub_one_eq_mod (N >>> i) 1
    simp [this]
  change Nat.beq ((N >>> i) &&& 1) 1 = decide ((N >>> i) % 2 = 1)
  rw [h1, Bool.eq_iff_iff, decide_eq_true_eq, Nat.beq_eq]

def seenB (half V : Nat) (x y : Int) : Bool :=
  decide (inside half x y) && bitAt V (idx half x y)

theorem seen_seenB {half V : Nat} {z : Int × Int} (h : Seen half V z) : seenB half V z.1 z.2 = true := by
  unfold seenB; rw [bitAt_eq, h.2]; simp [h.1]

def colorCodeB (half N : Nat) (x y : Int) : Nat :=
  bif decide (inside half x y) then cellCode N (idx half x y) else 0

theorem colorCodeB_eq {half N : Nat} {B : Grid} (h : Describes half N B) (x y : Int) :
    B x y = Color.fromNat (colorCodeB half N x y) := by
  unfold colorCodeB
  by_cases hd : inside half x y
  · simp only [decide_eq_true hd, cond_true, h.1 x y hd, colorAt_eq_fromNat]
  · simp only [decide_eq_false hd, cond_false, h.2 x y hd]; rfl

def inStrip (f : Fold) (z : Int × Int) : Prop :=
  (f.cx < z.1 ∧ z.1 ≤ f.cx + f.d) ∧ (f.cy < z.2 ∧ z.2 ≤ f.cy + f.d)

instance (f : Fold) (z : Int × Int) : Decidable (inStrip f z) := by unfold inStrip; infer_instance

theorem inStrip_fold {f : Fold} (hf : FoldOK f) {z : Int × Int} (h : inStrip f z) :
    inStrip f (fold f z) := by
  unfold inStrip at h ⊢
  unfold fold
  obtain ⟨hd, hx1, hx2, hy1, hy2⟩ := hf
  have h1 := fold1_cases f.cx f.d f.sx z.1
  have h2 := fold1_cases f.cy f.d f.sy z.2
  simp only
  constructor <;> (rcases h1 with ⟨_, h1'⟩ | ⟨_, h1'⟩ <;> rcases h2 with ⟨_, h2'⟩ | ⟨_, h2'⟩ <;> omega)

theorem inStrip_F {f : Fold} (hf : FoldOK f) {z : Int × Int} (h : inStrip f z) (k : Nat) :
    inStrip f (F f k z) := by
  induction k generalizing z with
  | zero => exact h
  | succ k ih => exact ih (inStrip_fold hf h)

def forallBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, q => q n && forallBelow n q

theorem forallBelow_ok {n : Nat} {q : Nat → Bool} (h : forallBelow n q = true) :
    ∀ i, i < n → q i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [forallBelow, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ih h.2 i hi
    · exact h.1

/-- Check that no square inside the central strip intersection `(cx, cx+d] × (cy, cy+d]` was visited. -/
def stripEmptyB (half V : Nat) (f : Fold) : Bool :=
  forallBelow f.d.toNat fun i =>
    forallBelow f.d.toNat fun j =>
      not (seenB half V (f.cx + 1 + (i : Int)) (f.cy + 1 + (j : Int)))

theorem stripEmpty_ok {half V : Nat} {f : Fold} (hf : FoldOK f) (hs : stripEmptyB half V f = true) :
    ∀ z, inStrip f z → ¬ Seen half V z := by
  intro z hz hv
  have hd : 0 < f.d := hf.1
  have hi : (z.1 - f.cx - 1).toNat < f.d.toNat := by unfold inStrip at hz; omega
  have hj : (z.2 - f.cy - 1).toNat < f.d.toNat := by unfold inStrip at hz; omega
  have h1 := forallBelow_ok (forallBelow_ok hs _ hi) _ hj
  have ex : f.cx + 1 + ((z.1 - f.cx - 1).toNat : Int) = z.1 := by unfold inStrip at hz; omega
  have ey : f.cy + 1 + ((z.2 - f.cy - 1).toNat : Int) = z.2 := by unfold inStrip at hz; omega
  rw [ex, ey, seen_seenB hv] at h1
  cases h1

/-- Neither `z` nor its iterated folds were visited in cycle 0 (stops as soon as it enters `inStrip f`). -/
def untouched (half V : Nat) (f : Fold) : Nat → Int × Int → Bool
  | 0, _ => false
  | n + 1, z => not (seenB half V z.1 z.2) && (decide (inStrip f z) || untouched half V f n (fold f z))

theorem untouched_ok (half V : Nat) (f : Fold) (hf : FoldOK f) (hs : stripEmptyB half V f = true) (n : Nat) :
    ∀ z, untouched half V f n z = true → ∀ k, ¬ Seen half V (F f k z) := by
  induction n with
  | zero => intro z h; simp [untouched] at h
  | succ n ih =>
    intro z h k hk
    simp only [untouched, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    have h0 : ¬ Seen half V z := fun hv => by rw [seen_seenB hv] at h1; cases h1
    rcases h2 with h2 | h2
    · exact stripEmpty_ok hf hs (F f k z) (inStrip_F hf h2 k) hk
    · cases k with
      | zero => exact h0 hk
      | succ k => exact ih _ h2 k hk

def cellOK (half N0 N1 V : Nat) (f : Fold) (z : Int × Int) : Bool :=
  Nat.beq (colorCodeB half N1 z.1 z.2) (colorCodeB half N0 (fold f z).1 (fold f z).2) ||
  untouched half V f (half + 4) (fold f z)

def leftoverB (half N0 N1 V : Nat) (f : Fold) : Bool :=
  let rad := half + f.d.toNat
  forallBelow (2 * rad) fun i =>
    forallBelow (2 * rad) fun j =>
      cellOK half N0 N1 V f ((i : Int) - (rad : Int), (j : Int) - (rad : Int))

theorem leftover_ok {half N0 N1 V : Nat} {f : Fold} {B0 B1 : Grid}
    (h0 : Describes half N0 B0) (h1 : Describes half N1 B1)
    (hf : FoldOK f) (hs : stripEmptyB half V f = true) (h : leftoverB half N0 N1 V f = true)
    (z : Int × Int) (k : Nat) (hv : Seen half V (F f (k + 1) z)) :
    B1 z.1 z.2 = B0 (fold f z).1 (fold f z).2 := by
  let rad := half + f.d.toNat
  by_cases hz : (-(rad : Int) ≤ z.1 ∧ z.1 < (rad : Int)) ∧ (-(rad : Int) ≤ z.2 ∧ z.2 < (rad : Int))
  · have a := forallBelow_ok (forallBelow_ok h (z.1 + (rad : Int)).toNat (by omega)) (z.2 + (rad : Int)).toNat (by omega)
    have e : ((((z.1 + (rad : Int)).toNat : Nat) : Int) - (rad : Int),
              (((z.2 + (rad : Int)).toNat : Nat) : Int) - (rad : Int)) = z :=
      Prod.ext (by simp only; omega) (by simp only; omega)
    have a' : cellOK half N0 N1 V f z = true := by rw [← e]; exact a
    simp only [cellOK, Bool.or_eq_true, Nat.beq_eq] at a'
    rcases a' with a | a
    · rw [colorCodeB_eq h0, colorCodeB_eq h1, a]
    · exact absurd hv (untouched_ok half V f hf hs (half + 4) _ a k)
  · have hd : 0 < f.d := hf.1
    have hrad : (rad : Int) = (half : Int) + f.d := by
      simp only [rad]; omega
    have e1 : ¬ inside half z.1 z.2 := by unfold inside; omega
    have e2 : ¬ inside half (fold f z).1 (fold f z).2 := by
      unfold inside fold
      have c1 := fold1_cases f.cx f.d f.sx z.1
      have c2 := fold1_cases f.cy f.d f.sy z.2
      obtain ⟨_, hx1, hx2, hy1, hy2⟩ := hf
      simp only
      rcases c1 with ⟨_, h1'⟩ | ⟨_, h1'⟩ <;> rcases c2 with ⟨_, h2'⟩ | ⟨_, h2'⟩ <;> omega
    rw [h1.2 _ _ e1, h0.2 _ _ e2]


/-!
Part 7: full certificate, checker, and main soundness theorems.
-/

structure Certificate where
  rule : Rule
  initColor : Color
  px : Int
  py : Int
  half : Nat
  steps : List Nat
  bs : List Block
  f : Fold
  xmin : Int
  xmax : Int
  ymin : Int
  ymax : Int

def initBoard (half : Nat) (c : Color) (px py : Int) : Nat :=
  Nat.shiftLeft c.toNat (Nat.mul 2 (idx half px py))

theorem initBoard_ok {half : Nat} (c : Color) {px py : Int} (hp : inside half px py) :
    Describes half (initBoard half c px py) (start c px py).grid := by
  constructor
  · intro x y hxy
    simp only [start]
    rw [colorAt_eq_fromNat]
    unfold initBoard cellCode
    have hsh : ((c.toNat <<< (2 * idx half px py)) >>> (2 * idx half x y)) &&& 3 =
        if x = px ∧ y = py then c.toNat else 0 := by
      by_cases e : x = px ∧ y = py
      · obtain ⟨rfl, rfl⟩ := e
        simp only [and_self, ↓reduceIte]
        have h1 : (c.toNat <<< (2 * idx half x y)) >>> (2 * idx half x y) = c.toNat := by
          rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
        rw [h1]
        cases c <;> rfl
      · simp only [e, ↓reduceIte]
        have hne : idx half x y ≠ idx half px py := fun h' => e ((idx_inj hxy hp).mp h')
        apply Nat.eq_of_testBit_eq
        intro k
        simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.zero_testBit]
        by_cases hk : k < 2
        · by_cases hge : 2 * idx half px py ≤ 2 * idx half x y + k
          · have hbig : 2 ≤ 2 * idx half x y + k - 2 * idx half px py := by omega
            have hclt : c.toNat < 4 := by cases c <;> decide
            have hct : c.toNat.testBit (2 * idx half x y + k - 2 * idx half px py) = false :=
              testBit_lt4_ge2 c.toNat _ hclt hbig
            simp [hct]
          · simp [decide_eq_false hge]
        · have h3 : (3 : Nat).testBit k = false := testBit_lt4_ge2 3 k (by decide) (by omega)
          simp [h3]
    change (if x = px ∧ y = py then c else .c0) =
           Color.fromNat (((c.toNat <<< (2 * idx half px py)) >>> (2 * idx half x y)) &&& 3)
    rw [hsh]
    by_cases e : x = px ∧ y = py
    · simp [e, Color.fromNat_toNat]
    · simp only [e, ↓reduceIte]; rfl
  · intro x y hxy
    simp only [start]
    have : ¬ (x = px ∧ y = py) := by rintro ⟨rfl, rfl⟩; exact hxy hp
    simp [this]

instance (f : Fold) : Decidable (FoldOK f) := by unfold FoldOK; infer_instance
instance (cut d s L gL : Int) : Decidable (LowOK cut d s L gL) := by unfold LowOK; infer_instance
instance (cut d s R gR : Int) : Decidable (HighOK cut d s R gR) := by unfold HighOK; infer_instance
instance (cut d s l g u : Int) (a k : Nat) : Decidable (AxisOK cut d s l g u a k) := by unfold AxisOK; infer_instance
instance (f : Fold) (b : Block) (gx gy : Int) (l : Int × Int) : Decidable (LetterOK f b gx gy l) := by
  unfold LetterOK; infer_instance
instance (d ux uy : Int) : Decidable (Straight d ux uy) := by unfold Straight; infer_instance
instance (r : Rule) (d : Int) (b : Block) (p : Pose) : Decidable (KindOK r d b p) := by unfold KindOK; infer_instance
instance (d s lo hi coord g u : Int) (a k : Nat) : Decidable (AxisInBox d s lo hi coord g u a k) := by
  unfold AxisInBox; infer_instance
instance (f : Fold) (xmin xmax ymin ymax : Int) (b : Block) (gx gy : Int) (l : Int × Int) :
    Decidable (CellInBox f xmin xmax ymin ymax b gx gy l) := by unfold CellInBox; infer_instance

def goodB (r : Rule) (f : Fold) : List Block → Pose → Int → Int → Bool
  | [], _, _, _ => true
  | b :: bs, p, gx, gy =>
      decide (KindOK r f.d b p) &&
      ((cells r b.w p).all (fun l => decide (LetterOK f b gx gy l)) &&
       goodB r f bs (endPose r (rep (b.n 0) b.w) p) (gx + b.k * b.ux) (gy + b.k * b.uy))

theorem goodB_ok (r : Rule) (f : Fold) (bs : List Block) :
    ∀ p gx gy, goodB r f bs p gx gy = true → Good r f bs p gx gy := by
  induction bs with
  | nil => intro p gx gy _; trivial
  | cons b bs ih =>
    intro p gx gy h
    simp only [goodB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact ⟨h.1, h.2.1, ih _ _ _ h.2.2⟩

def boxInsideB (r : Rule) (f : Fold) (xmin xmax ymin ymax : Int) : List Block → Pose → Int → Int → Bool
  | [], _, _, _ => true
  | b :: bs, p, gx, gy =>
      (cells r b.w p).all (fun l => decide (CellInBox f xmin xmax ymin ymax b gx gy l)) &&
      boxInsideB r f xmin xmax ymin ymax bs (endPose r (rep (b.n 0) b.w) p) (gx + b.k * b.ux) (gy + b.k * b.uy)

theorem boxInsideB_ok (r : Rule) (f : Fold) (xmin xmax ymin ymax : Int) (bs : List Block) :
    ∀ p gx gy, boxInsideB r f xmin xmax ymin ymax bs p gx gy = true → BoxInside r f xmin xmax ymin ymax bs p gx gy := by
  induction bs with
  | nil => intro p gx gy _; trivial
  | cons b bs ih =>
    intro p gx gy h
    simp only [boxInsideB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, ih _ _ _ h.2⟩

def blockHitsExtremeB (r : Rule) (isY : Bool) (target rate : Int) (b : Block) (p : Pose) (gx gy : Int) : Bool :=
  (cells r b.w p).any fun l =>
    let coord := if isY then l.2 else l.1
    let g := if isY then gy else gx
    let u := if isY then b.uy else b.ux
    decide ((coord = target ∧ g = rate) ∨ (coord + ((b.a : Int) - 1) * u = target ∧ g + (b.k : Int) * u = rate))

def lapHitsExtremeB (r : Rule) (isY : Bool) (target rate : Int) : List Block → Pose → Int → Int → Bool
  | [], _, _, _ => false
  | b :: bs, p, gx, gy =>
      blockHitsExtremeB r isY target rate b p gx gy ||
      lapHitsExtremeB r isY target rate bs (endPose r (rep (b.n 0) b.w) p) (gx + b.k * b.ux) (gy + b.k * b.uy)

theorem lapHitsExtremeB_ok (r : Rule) (isY : Bool) (target rate : Int) (bs : List Block) :
    ∀ p gx gy, lapHitsExtremeB r isY target rate bs p gx gy = true →
      LapHitsExtreme r isY target rate bs p gx gy := by
  induction bs with
  | nil => intro p gx gy h; simp [lapHitsExtremeB] at h
  | cons b bs ih =>
    intro p gx gy h
    simp only [lapHitsExtremeB, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · left
      simp only [blockHitsExtremeB, List.any_eq_true, decide_eq_true_eq] at h1
      exact h1
    · right; exact ih _ _ _ h2

/-- Two turn lists differ somewhere. -/
def differ : List Bool → List Bool → Bool
  | x :: xs, y :: ys => bif x == y then differ xs ys else true
  | _, _ => false

theorem differ_ok : ∀ (a b : List Bool), differ a b = true →
    ∃ (i : Nat) (hi1 : i < a.length) (hi2 : i < b.length),
      a[i]'hi1 ≠ b[i]'hi2 ∧ ∀ j (hj1 : j < a.length) (hj2 : j < b.length), j < i → a[j]'hj1 = b[j]'hj2 := by
  intro a
  induction a with
  | nil => intro b h; simp [differ] at h
  | cons x xs ih =>
    intro b h
    cases b with
    | nil => simp [differ] at h
    | cons y ys =>
      by_cases e : x = y
      · subst e
        simp only [differ, beq_self_eq_true, cond_true] at h
        obtain ⟨i, h1, h2, h3, h4⟩ := ih ys h
        refine ⟨i + 1, by simp; omega, by simp; omega, by simpa using h3, ?_⟩
        intro j hj1 hj2 hj
        cases j with
        | zero => rfl
        | succ j => exact h4 j (by simpa using hj1) (by simpa using hj2) (by omega)
      · refine ⟨0, by simp, by simp, by simpa using e, ?_⟩
        intro j _ _ hj; omega

def breaksB (r : Rule) : List Block → Bool
  | b :: c :: rest =>
      (decide (1 ≤ b.k) && (decide (1 ≤ c.a) && differ (b.w.map (ruleTurn r)) (c.w.map (ruleTurn r)))) ||
      breaksB r (c :: rest)
  | _ => false

theorem breaksB_ok (r : Rule) (bs : List Block) (h : breaksB r bs = true) : Breaks r bs := by
  induction bs with
  | nil => simp [breaksB] at h
  | cons b rest ih =>
    cases rest with
    | nil => simp [breaksB] at h
    | cons c suf =>
      simp only [breaksB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨hk, ha, hd⟩ | h2
      · obtain ⟨i, h1, h2, h3, h4⟩ := differ_ok _ _ hd
        have h1' : i < b.w.length := by simpa using h1
        have h2' : i < c.w.length := by simpa using h2
        refine ⟨[], b, c, suf, i, h1', h2', rfl, hk, ha, ?_, ?_⟩
        · simpa [List.getElem_map] using h3
        · intro j hj1 hj2 hj
          have := h4 j (by simpa using hj1) (by simpa using hj2) hj
          simpa [List.getElem_map] using this
      · obtain ⟨pre, b', c', suf', i, hi1, hi2, heq, rest'⟩ := ih h2
        exact ⟨b :: pre, b', c', suf', i, hi1, hi2, by rw [heq]; rfl, rest'⟩

def poseOf (half : Nat) (e : Sim) : Pose :=
  ⟨(e.X : Int) - (half : Int), (e.Y : Int) - (half : Int), dirx e.D, diry e.D⟩

theorem Tracks.pose {half : Nat} {e : Sim} {B : Grid} {p : Pose} (h : Tracks half e B p) :
    p = poseOf half e := by
  obtain ⟨x, y, dx, dy⟩ := p
  have h1 := h.px; have h2 := h.py; have h3 := h.dx; have h4 := h.dy
  simp only at h1 h2 h3 h4
  subst h1; subst h2; subst h3; subst h4; rfl

def checkLap (c : Certificate) (e0 : Sim) (g1 : Reader) : Bool :=
  let gx : Int := (g1.e.X : Int) - (e0.X : Int)
  let gy : Int := (g1.e.Y : Int) - (e0.Y : Int)
  let p0 := poseOf c.half e0
  Nat.beq g1.e.D e0.D &&
  (decide (drift c.bs gx gy = (gx, gy)) &&
  (goodB c.rule c.f c.bs p0 gx gy &&
  (boxInsideB c.rule c.f c.xmin c.xmax c.ymin c.ymax c.bs p0 gx gy &&
  (lapHitsExtremeB c.rule false c.xmin c.f.sx c.bs p0 gx gy &&
  (lapHitsExtremeB c.rule false c.xmax (c.f.sx + c.f.d) c.bs p0 gx gy &&
  (lapHitsExtremeB c.rule true c.ymin c.f.sy c.bs p0 gx gy &&
  (lapHitsExtremeB c.rule true c.ymax (c.f.sy + c.f.d) c.bs p0 gx gy &&
  (stripEmptyB c.half g1.V c.f &&
   leftoverB c.half e0.N g1.e.N g1.V c.f))))))))

def check (c : Certificate) : Bool :=
  decide (1 ≤ c.half) &&
  (decide (inside c.half c.px c.py) &&
  (decide (FoldOK c.f) &&
  (decide (c.f.sx < 0 ∧ 0 < c.f.sx + c.f.d ∧ c.f.sy < 0 ∧ 0 < c.f.sy + c.f.d) &&
  (breaksB c.rule c.bs &&
  match runSum c.rule c.half c.steps ⟨initBoard c.half c.initColor c.px c.py, c.half, c.half, 0⟩ with
  | none => false
  | some e0 =>
    match readBlocks c.rule c.half c.bs ⟨e0, 0⟩ with
    | none => false
    | some g1 => checkLap c e0 g1))))

/-- Summary theorem bundled for every certified start:
    1. Exact cycle step count `A + B * m` and exact cycle bounding box
       `[xmin + m*sx, xmax + m*(sx+d)] × [ymin + m*sy, ymax + m*(sy+d)]` (all four sides attained).
    2. Unbounded growth of the bounding box in all four cardinal directions.
    3. Non-periodic turn sequence (no period `Q > 0`, so no highway ever forms). -/
structure Proved (c : Certificate) : Prop where
  cycle_len : ∀ m : Nat, (word c.bs m).length = (word c.bs 0).length + m * growth c.bs
  cycle_in_box : ∀ m i : Nat, i < (word c.bs m).length →
      let z := pos c.rule (start c.initColor c.px c.py) (total c.steps + lapStart c.bs m + i)
      c.xmin + m * c.f.sx ≤ z.1 ∧ z.1 ≤ c.xmax + m * (c.f.sx + c.f.d) ∧
      c.ymin + m * c.f.sy ≤ z.2 ∧ z.2 ≤ c.ymax + m * (c.f.sy + c.f.d)
  cycle_hits_west : ∀ m : Nat, ∃ i < (word c.bs m).length,
      (pos c.rule (start c.initColor c.px c.py) (total c.steps + lapStart c.bs m + i)).1 = c.xmin + m * c.f.sx
  cycle_hits_east : ∀ m : Nat, ∃ i < (word c.bs m).length,
      (pos c.rule (start c.initColor c.px c.py) (total c.steps + lapStart c.bs m + i)).1 = c.xmax + m * (c.f.sx + c.f.d)
  cycle_hits_south : ∀ m : Nat, ∃ i < (word c.bs m).length,
      (pos c.rule (start c.initColor c.px c.py) (total c.steps + lapStart c.bs m + i)).2 = c.ymin + m * c.f.sy
  cycle_hits_north : ∀ m : Nat, ∃ i < (word c.bs m).length,
      (pos c.rule (start c.initColor c.px c.py) (total c.steps + lapStart c.bs m + i)).2 = c.ymax + m * (c.f.sy + c.f.d)
  unbounded : ∀ M : Int,
      (∃ t, (pos c.rule (start c.initColor c.px c.py) t).1 ≤ -M) ∧
      (∃ t, M ≤ (pos c.rule (start c.initColor c.px c.py) t).1) ∧
      (∃ t, (pos c.rule (start c.initColor c.px c.py) t).2 ≤ -M) ∧
      (∃ t, M ≤ (pos c.rule (start c.initColor c.px c.py) t).2)
  never_periodic : ∀ Q : Nat, 0 < Q →
      ¬ ∃ T, ∀ t, T ≤ t → turn c.rule (start c.initColor c.px c.py) (t + Q) = turn c.rule (start c.initColor c.px c.py) t

/-- **Main soundness theorem.** If `check c = true`, then `Proved c` holds. -/
theorem sound (c : Certificate) (h : check c = true) : Proved c := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hhalf, hpin, hfold, hgrows, hbrk, hrest⟩ := h
  split at hrest
  · cases hrest
  · rename_i e0 he0
    split at hrest
    · cases hrest
    · rename_i g1 hg1
      simp only [checkLap, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at hrest
      obtain ⟨hD, hdrift, hgood, hbox, hwest, heast, hsouth, hnorth, hstrip, hleft⟩ := hrest
      have r0 : Tracks c.half ⟨initBoard c.half c.initColor c.px c.py, c.half, c.half, 0⟩
          (start c.initColor c.px c.py).grid (start c.initColor c.px c.py).pose :=
        ⟨initBoard_ok c.initColor hpin, by simp [start], by simp [start], by simp [start, dirx], by simp [start, diry],
          by simp, by simp; omega, by simp; omega⟩
      have r1 := runSum_ok c.rule c.half c.steps r0 he0
      generalize hs0 : run c.rule (total c.steps) (start c.initColor c.px c.py) = s0 at r1
      obtain ⟨B0, p0⟩ := s0
      simp only at r1
      have l1 : DidRead c.rule c.half (word c.bs 0) B0 p0 ⟨e0, 0⟩ g1 := readBlocks_ok c.rule c.half c.bs r1 hg1
      have hp0 := r1.pose
      have hp1 := l1.tracks.pose
      rw [← hp0] at hgood hbox hwest heast hsouth hnorth
      let gx : Int := (g1.e.X : Int) - (e0.X : Int)
      let gy : Int := (g1.e.Y : Int) - (e0.Y : Int)
      have hgood' := goodB_ok c.rule c.f c.bs p0 gx gy hgood
      have hbox' := boxInsideB_ok c.rule c.f c.xmin c.xmax c.ymin c.ymax c.bs p0 gx gy hbox
      have cert : Valid c.rule c.f c.bs p0 gx gy B0 (Seen c.half g1.V) :=
        { foldOK := hfold
          good := hgood'
          drift_eq := hdrift
          closes := by
            rw [hp1, hp0]
            simp only [poseOf, Pose.shift, hD, Pose.mk.injEq, and_true]
            constructor <;> omega
          reads0 := l1.reads
          visited := l1.fresh
          leftover := fun z k hv => leftover_ok r1.grid l1.tracks.grid hfold hstrip hleft z k hv }
      have hpos_m : ∀ (m i : Nat) (hi : i < (word c.bs m).length),
          pos c.rule (start c.initColor c.px c.py) (total c.steps + lapStart c.bs m + i) =
          (cells c.rule (word c.bs m) (p0.shift (m * gx) (m * gy)))[i]'(by rw [cells_length]; exact hi) := by
        intro m i hi
        have hrm := cycle_reads cert m
        obtain ⟨hpm, _⟩ := all_laps cert m
        have hst : run c.rule (lapStart c.bs m) ⟨B0, p0⟩ =
            ⟨(run c.rule (lapStart c.bs m) ⟨B0, p0⟩).grid, p0.shift (m * gx) (m * gy)⟩ := by
          cases hs : run c.rule (lapStart c.bs m) ⟨B0, p0⟩ with
          | mk Bm pm => simp only [hs] at hpm; simp [hpm]
        have hr := (run_of_reads c.rule _ _ _ hrm).2.2 i (by rw [cells_length]; exact hi)
        simp only [pos, run_add, hs0] at hr ⊢
        rw [hst]; exact hr
      have hW : ∀ m : Nat, ∃ i < (word c.bs m).length,
          (pos c.rule (start c.initColor c.px c.py) (total c.steps + lapStart c.bs m + i)).1 = c.xmin + m * c.f.sx := by
        intro m
        obtain ⟨z, hz, hval⟩ := lap_hits_extreme false c.xmin c.f.sx c.bs hgood'
          (lapHitsExtremeB_ok c.rule false c.xmin c.f.sx c.bs p0 gx gy hwest) m
        obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hz
        have hi' : i < (word c.bs m).length := by rw [← cells_length c.rule (word c.bs m) _]; exact hi
        refine ⟨i, hi', ?_⟩
        rw [hpos_m m i hi', heq]; simpa using hval
      have hE : ∀ m : Nat, ∃ i < (word c.bs m).length,
          (pos c.rule (start c.initColor c.px c.py) (total c.steps + lapStart c.bs m + i)).1 = c.xmax + m * (c.f.sx + c.f.d) := by
        intro m
        obtain ⟨z, hz, hval⟩ := lap_hits_extreme false c.xmax (c.f.sx + c.f.d) c.bs hgood'
          (lapHitsExtremeB_ok c.rule false c.xmax (c.f.sx + c.f.d) c.bs p0 gx gy heast) m
        obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hz
        have hi' : i < (word c.bs m).length := by rw [← cells_length c.rule (word c.bs m) _]; exact hi
        refine ⟨i, hi', ?_⟩
        rw [hpos_m m i hi', heq]; simpa using hval
      have hS : ∀ m : Nat, ∃ i < (word c.bs m).length,
          (pos c.rule (start c.initColor c.px c.py) (total c.steps + lapStart c.bs m + i)).2 = c.ymin + m * c.f.sy := by
        intro m
        obtain ⟨z, hz, hval⟩ := lap_hits_extreme true c.ymin c.f.sy c.bs hgood'
          (lapHitsExtremeB_ok c.rule true c.ymin c.f.sy c.bs p0 gx gy hsouth) m
        obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hz
        have hi' : i < (word c.bs m).length := by rw [← cells_length c.rule (word c.bs m) _]; exact hi
        refine ⟨i, hi', ?_⟩
        rw [hpos_m m i hi', heq]; simpa using hval
      have hN : ∀ m : Nat, ∃ i < (word c.bs m).length,
          (pos c.rule (start c.initColor c.px c.py) (total c.steps + lapStart c.bs m + i)).2 = c.ymax + m * (c.f.sy + c.f.d) := by
        intro m
        obtain ⟨z, hz, hval⟩ := lap_hits_extreme true c.ymax (c.f.sy + c.f.d) c.bs hgood'
          (lapHitsExtremeB_ok c.rule true c.ymax (c.f.sy + c.f.d) c.bs p0 gx gy hnorth) m
        obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hz
        have hi' : i < (word c.bs m).length := by rw [← cells_length c.rule (word c.bs m) _]; exact hi
        refine ⟨i, hi', ?_⟩
        rw [hpos_m m i hi', heq]; simpa using hval
      refine
        { cycle_len := word_length c.bs
          cycle_in_box := fun m i hi => by
            rw [hpos_m m i hi]
            exact lap_cells_in_box hfold c.bs hgood' hbox' m _ (List.getElem_mem _)
          cycle_hits_west := hW
          cycle_hits_east := hE
          cycle_hits_south := hS
          cycle_hits_north := hN
          unbounded := fun M => by
            obtain ⟨hsx, hsdx, hsy, hsdy⟩ := hgrows
            refine ⟨?_, ?_, ?_, ?_⟩
            · let m := (c.xmin + M).toNat + 1
              obtain ⟨i, _, hi⟩ := hW m
              refine ⟨total c.steps + lapStart c.bs m + i, ?_⟩
              rw [hi]
              have : (m : Int) * c.f.sx ≤ -(m : Int) := by
                have := Int.mul_le_mul_of_nonneg_left (show c.f.sx ≤ -1 by omega) (Int.natCast_nonneg m)
                omega
              omega
            · let m := (M - c.xmax).toNat + 1
              obtain ⟨i, _, hi⟩ := hE m
              refine ⟨total c.steps + lapStart c.bs m + i, ?_⟩
              rw [hi]
              have : (m : Int) ≤ (m : Int) * (c.f.sx + c.f.d) := by
                have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ c.f.sx + c.f.d by omega) (Int.natCast_nonneg m)
                omega
              omega
            · let m := (c.ymin + M).toNat + 1
              obtain ⟨i, _, hi⟩ := hS m
              refine ⟨total c.steps + lapStart c.bs m + i, ?_⟩
              rw [hi]
              have : (m : Int) * c.f.sy ≤ -(m : Int) := by
                have := Int.mul_le_mul_of_nonneg_left (show c.f.sy ≤ -1 by omega) (Int.natCast_nonneg m)
                omega
              omega
            · let m := (M - c.ymax).toNat + 1
              obtain ⟨i, _, hi⟩ := hN m
              refine ⟨total c.steps + lapStart c.bs m + i, ?_⟩
              rw [hi]
              have : (m : Int) ≤ (m : Int) * (c.f.sy + c.f.d) := by
                have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ c.f.sy + c.f.d by omega) (Int.natCast_nonneg m)
                omega
              omega
          never_periodic := never_periodic cert (breaksB_ok c.rule c.bs hbrk)
            (start c.initColor c.px c.py) (total c.steps) hs0 }

/-!
Part 8: long runs in pieces. A start that takes long to become regular is run in pieces, each a theorem of its own,
so that Lean does not need much memory.
-/

def Sim.same (e g : Sim) : Bool :=
  Nat.beq e.N g.N && (Nat.beq e.X g.X && (Nat.beq e.Y g.Y && Nat.beq e.D g.D))

theorem Sim.same_ok {e g : Sim} (h : e.same g = true) : e = g := by
  simp only [Sim.same, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases e; cases g; simp_all

/-- `2 ^ l` steps lead from `e` to `g`. -/
def leads (r : Rule) (half l : Nat) (e g : Sim) : Bool :=
  match runPow r half l e with
  | none => false
  | some e' => e'.same g

theorem leads_ok {r : Rule} {half l : Nat} {e g : Sim} (h : leads r half l e g = true) : runPow r half l e = some g := by
  unfold leads at h
  split at h
  · cases h
  · rename_i e' he
    rw [he, Sim.same_ok h]

theorem runSum_cons {r : Rule} {half l : Nat} {ls : List Nat} {e g e' : Sim}
    (h : leads r half l e g = true) (t : runSum r half ls g = some e') : runSum r half (l :: ls) e = some e' := by
  simp only [runSum, leads_ok h]; exact t

theorem runSum_append (r : Rule) (half : Nat) (a b : List Nat) :
    ∀ {e g : Sim}, runSum r half a e = some g → runSum r half (a ++ b) e = runSum r half b g := by
  induction a with
  | nil => intro e g h; simp only [runSum, Option.some.injEq] at h; subst h; rfl
  | cons l ls ih =>
    intro e g h
    simp only [runSum, Option.bind_eq_some_iff] at h
    obtain ⟨e1, h1, h2⟩ := h
    simp only [List.cons_append, runSum, h1]
    exact ih h2

/-- the board and the ant at the start -/
def Certificate.first (c : Certificate) : Sim :=
  ⟨initBoard c.half c.initColor c.px c.py, c.half, c.half, 0⟩

/-- `checkLap` without its last part, `leftoverB` -/
def checkLapMost (c : Certificate) (e0 : Sim) (g1 : Reader) : Bool :=
  let gx : Int := (g1.e.X : Int) - (e0.X : Int)
  let gy : Int := (g1.e.Y : Int) - (e0.Y : Int)
  let p0 := poseOf c.half e0
  Nat.beq g1.e.D e0.D &&
  (decide (drift c.bs gx gy = (gx, gy)) &&
  (goodB c.rule c.f c.bs p0 gx gy &&
  (boxInsideB c.rule c.f c.xmin c.xmax c.ymin c.ymax c.bs p0 gx gy &&
  (lapHitsExtremeB c.rule false c.xmin c.f.sx c.bs p0 gx gy &&
  (lapHitsExtremeB c.rule false c.xmax (c.f.sx + c.f.d) c.bs p0 gx gy &&
  (lapHitsExtremeB c.rule true c.ymin c.f.sy c.bs p0 gx gy &&
  (lapHitsExtremeB c.rule true c.ymax (c.f.sy + c.f.d) c.bs p0 gx gy &&
   stripEmptyB c.half g1.V c.f)))))))

/-- Everything but `leftoverB`: the pieces have led to `e`, the first cycle begins in `e0` and ends in `g`. -/
def checkMost (c : Certificate) (rest : List Nat) (e e0 : Sim) (g : Reader) : Bool :=
  decide (1 ≤ c.half) &&
  (decide (inside c.half c.px c.py) &&
  (decide (FoldOK c.f) &&
  (decide (c.f.sx < 0 ∧ 0 < c.f.sx + c.f.d ∧ c.f.sy < 0 ∧ 0 < c.f.sy + c.f.d) &&
  (breaksB c.rule c.bs &&
  match runSum c.rule c.half rest e with
  | none => false
  | some e1 =>
    match readBlocks c.rule c.half c.bs ⟨e1, 0⟩ with
    | none => false
    | some g1 => e1.same e0 && (g1.e.same g.e && (Nat.beq g1.V g.V && checkLapMost c e1 g1))))))

/-- `leftoverB` for the `n` columns from number `lo` on -/
def columnsB (half N0 N1 V : Nat) (f : Fold) (lo n : Nat) : Bool :=
  let rad := half + f.d.toNat
  forallBelow n fun i =>
    forallBelow (2 * rad) fun j =>
      cellOK half N0 N1 V f (((lo + i : Nat) : Int) - (rad : Int), (j : Int) - (rad : Int))

theorem forallBelow_of {n : Nat} {q : Nat → Bool} (h : ∀ i, i < n → q i = true) : forallBelow n q = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [forallBelow, Bool.and_eq_true]
    exact ⟨h n (Nat.lt_succ_self n), ih fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

theorem columns_cons {half N0 N1 V : Nat} {f : Fold} {lo n m : Nat} (h : columnsB half N0 N1 V f lo n = true)
    (t : columnsB half N0 N1 V f (lo + n) m = true) : columnsB half N0 N1 V f lo (n + m) = true := by
  apply forallBelow_of
  intro i hi
  by_cases hn : i < n
  · exact forallBelow_ok h i hn
  · have := forallBelow_ok t (i - n) (by omega)
    rwa [show lo + n + (i - n) = lo + i by omega] at this

theorem leftover_of_columns {half N0 N1 V : Nat} {f : Fold}
    (h : columnsB half N0 N1 V f 0 (2 * (half + f.d.toNat)) = true) : leftoverB half N0 N1 V f = true := by
  apply forallBelow_of
  intro i hi
  have := forallBelow_ok h i hi
  rwa [Nat.zero_add] at this

theorem check_of_pieces {c : Certificate} {pre rest : List Nat} {e e0 : Sim} {g : Reader} (hs : c.steps = pre ++ rest)
    (h : runSum c.rule c.half pre c.first = some e) (hm : checkMost c rest e e0 g = true)
    (hl : columnsB c.half e0.N g.e.N g.V c.f 0 (2 * (c.half + c.f.d.toNat)) = true) : check c = true := by
  have hl := leftover_of_columns hl
  simp only [checkMost, Bool.and_eq_true] at hm
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm
  split at h6
  · cases h6
  · rename_i e1 he1
    split at h6
    · cases h6
    · rename_i g1 hg1
      simp only [Bool.and_eq_true, Nat.beq_eq] at h6
      obtain ⟨a1, a2, a3, a4⟩ := h6
      have a1 := Sim.same_ok a1
      have a2 := Sim.same_ok a2
      subst a1
      rw [← a2, ← a3] at hl
      have run_eq : runSum c.rule c.half c.steps ⟨initBoard c.half c.initColor c.px c.py, c.half, c.half, 0⟩ = some e1 := by
        rw [hs]; exact (runSum_append _ _ _ _ h).trans he1
      have lap : checkLap c e1 g1 = true := by
        simp only [checkLapMost, Bool.and_eq_true] at a4
        obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := a4
        simp only [checkLap, Bool.and_eq_true]
        exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, hl⟩
      simp only [check, Bool.and_eq_true]
      refine ⟨h1, h2, h3, h4, h5, ?_⟩
      rw [run_eq]; simp only [hg1]; exact lap

end FourColourAnt

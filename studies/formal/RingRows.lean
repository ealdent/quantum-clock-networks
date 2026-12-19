import Formal.RingTensor
import Mathlib.Tactic.FieldSimp

/-!
Terminal Bell contractions, including both satellites. The inputs below are
post-calibration row coefficients. The square roots and mixtures needed
at intermediate measurements are handled separately.
-/
noncomputable section
namespace RingRows
open RingCorners RingTensor

inductive Mode where
  | single
  | double
  deriving DecidableEq

def first : Mode → Four → Bit
  | .single => hi
  | .double => lo

def ref : Mode → Cell
  | .single => (1,1)
  | .double => (0,2)

def left : Cell := (0,0)
def right : Cell := (3,3)
def middle := Finset.univ.filter (fun z : Cell => ordinary z.1 z.2)

theorem mem_middle {z : Cell} : z ∈ middle ↔ ordinary z.1 z.2 := by simp [middle]
theorem ref_middle (m : Mode) : ref m ∈ middle := by cases m <;> decide

/-- The first argument sets the joint laboratory inputs, the second the
satellites. They can differ because the physical identity is complete on
the whole input space, even on strings outside the probe code. -/
abbrev Tests := Cell → Cell → ℝ

def tests (m : Mode) (G : Grid ℝ) (P Q : Block ℝ) : Tests :=
  fun z w => G z.1 z.2 * P (hi w.1) (first m w.2) * Q (lo w.1) (lo w.2)

theorem swap (m : Mode) (G : Grid ℝ) (P Q : Block ℝ) (z w : Cell) :
    tests m G P Q z w * tests m G P Q w z = tests m G P Q z z * tests m G P Q w w := by
  unfold tests
  ring

/-- The unused entries in the single-link case can be zero. A single
two-level Bell index is in dot; two independent indices are in bil.
The Bell normalization is absorbed at the hub. -/
abbrev Core := (Four → Vector) × (Four → Vector) × (Bit → Form)
abbrev Row := Core × Form × Form

def raw (m : Mode) (v : Core) (x y : Four) : ℂ :=
  match m with
  | .single => dot (v.1 x) (v.2.1 y)
  | .double => bil (v.1 (pair (hi y) (hi x))) (v.2.2 (lo y)) (v.2.1 (pair (hi y) (lo x)))

def amp (m : Mode) (v : Row) (x y : Four) : ℂ :=
  raw m v.1 x y * v.2.1 (hi x) (first m y) * v.2.2 (lo x) (lo y)

def power {I J : Type*} (f : I → J → ℂ) (i : I) (j : J) := ‖f i j‖^2

def leaf (m : Mode) (v : Row) : Tests :=
  tests m (power (raw m v.1)) (power v.2.1) (power v.2.2)

theorem on_code (m : Mode) (v : Row) (z : Cell) :
    leaf m v z z = ‖amp m v z.1 z.2‖^2 := by
  simp only [leaf, tests, power, amp, norm_mul, mul_pow]

def rootTwo : ℂ := ↑(Real.sqrt 2)

theorem rootTwo_pos : 0 < Real.sqrt 2 := by positivity

theorem rootTwo_ne : rootTwo ≠ 0 := Complex.ofReal_ne_zero.mpr rootTwo_pos.ne'

theorem rootTwo_lt : Real.sqrt 2 < 2 := by
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem not_two : rootTwo ≠ 1 + 1 := by
  intro e
  have h := congrArg Complex.re e
  simp [rootTwo] at h
  linarith [rootTwo_lt]

def center (f : Grid ℂ) := (f 0 0 + f 3 3) / rootTwo

theorem center_sum (f : Grid ℂ) : f 0 0 + f 3 3 = rootTwo * center f := by
  rw [center, mul_div_cancel₀ _ rootTwo_ne]

def Flat (f : Grid ℂ) (c : ℂ) := ∀ x y, ordinary x y → f x y = c

def ratio (P : Form) := P 1 0 * P 0 1 / (P 0 0 * P 1 1)
def scale (P : Form) (a i : Bit) := P a 0 * P 0 i / P 0 0
def corr (r : ℂ) : Form := ![![1,1],![1,r]]

theorem scale_eq {P : Form} (nz : ∀ a i, P a i ≠ 0) (a i : Bit) :
    scale P a i = P a i * corr (ratio P) a i := by
  have z := nz 0 0
  have o := nz 1 1
  fin_cases a <;> fin_cases i
  · change P 0 0 * P 0 0 / P 0 0 = P 0 0 * 1
    field_simp
  · change P 0 0 * P 0 1 / P 0 0 = P 0 1 * 1
    field_simp
  · change P 1 0 * P 0 0 / P 0 0 = P 1 0 * 1
    field_simp
  · change P 1 0 * P 0 1 / P 0 0 = P 1 1 * ratio P
    unfold ratio
    field_simp

theorem ratio_ne {P : Form} (nz : ∀ a i, P a i ≠ 0) : ratio P ≠ 0 :=
  div_ne_zero (mul_ne_zero (nz 1 0) (nz 0 1)) (mul_ne_zero (nz 0 0) (nz 1 1))

/-- A regular one-link row cannot hide a zero at either satellite. -/
theorem satellites (v : Row) {c : ℂ} (nz : c ≠ 0) (h : Flat (amp .single v) c) :
    (∀ a i, v.2.1 a i ≠ 0) ∧ (∀ a i, v.2.2 a i ≠ 0) := by
  constructor
  · intro a i bad
    have d := h (pair a 0) (pair i 1) (by fin_cases a <;> fin_cases i <;> decide)
    simp only [amp, first, hi_pair, bad, mul_zero, zero_mul] at d
    exact nz d.symm
  · intro a i bad
    have d := h (pair 0 a) (pair 1 i) (by fin_cases a <;> fin_cases i <;> decide)
    simp only [amp, lo_pair, bad, mul_zero] at d
    exact nz d.symm

theorem normalized (f : Grid ℂ) {c : ℂ} (nz : c ≠ 0) (h : Flat f c) (X Y : ℂ)
    (x y : Four) : f x y / c * corr Y (hi x) (hi y) * corr X (lo x) (lo y) =
    table (f 0 0 / c) (f 3 3 / c) X Y x y := by
  by_cases a : ordinary x y
  · rw [h x y a, div_self nz]
    fin_cases x <;> fin_cases y <;> first
      | exact False.elim (by revert a; decide)
      | simp [corr, hi, lo, table, mul_comm]
  · unfold ordinary at a
    push Not at a
    by_cases b : x = 0 ∧ y = 0
    · obtain ⟨rfl,rfl⟩ := b
      simp [corr, hi, lo, table]
    · obtain ⟨rfl,rfl⟩ := a (fun hx hy => b ⟨hx,hy⟩)
      simp [corr, hi, lo, table]
      ring

theorem normalize_rank (v : Row) {c : ℂ} (nz : c ≠ 0) (h : Flat (amp .single v) c) :
    TwoTerms (table (amp .single v 0 0 / c) (amp .single v 3 3 / c)
      (ratio v.2.2) (ratio v.2.1)) := by
  obtain ⟨hp,hq⟩ := satellites v nz h
  let L (x : Four) := v.2.1 (hi x) 0 * v.2.2 (lo x) 0 / c
  let R (y : Four) := v.2.1 0 (hi y) / v.2.1 0 0 * (v.2.2 0 (lo y) / v.2.2 0 0)
  refine ⟨fun x => L x * v.1.1 x 0, fun x => L x * v.1.1 x 1,
    fun y => R y * v.1.2.1 y 0, fun y => R y * v.1.2.1 y 1, ?_⟩
  intro x y
  rw [← normalized _ nz h]
  calc
    _ = raw .single v.1 x y / c * scale v.2.1 (hi x) (hi y) * scale v.2.2 (lo x) (lo y) := by
      rw [scale_eq hp, scale_eq hq, amp, first]
      ring
    _ = _ := by
      simp only [raw, dot, scale, L, R, div_eq_mul_inv]
      ring

theorem single_corner (v : Row) {c : ℂ} (nz : c ≠ 0) (h : Flat (amp .single v) c)
    (sum : amp .single v 0 0 + amp .single v 3 3 = rootTwo * c) :
    amp .single v 0 0 = c ∨ amp .single v 3 3 = c := by
  obtain ⟨hp,hq⟩ := satellites v nz h
  have d : amp .single v 0 0 / c + amp .single v 3 3 / c = rootTwo := by
    rw [← add_div, sum, mul_div_cancel_right₀ _ nz]
  have a := (regular_row (ratio_ne hq) (ratio_ne hp) d not_two (normalize_rank v nz h)).2.2
  exact a.imp (fun e => (div_eq_one_iff_eq nz).mp e.1) (fun e => (div_eq_one_iff_eq nz).mp e.1)

def slice (f : Grid ℂ) (i j : Bit) : Form := fun a b => f (pair a b) (pair i j)

/-- No inverse or nonzero assumption on the two satellites is needed here.
In each determinant both satellite column factors occur exactly once. -/
theorem separate (v : Row) (i j : Bit) :
    det2 (slice (amp .double v) i j) =
    (det2 (fun a => v.1.1 (pair i a)) * det2 (fun b => v.1.2.1 (pair i b))) *
    (det2 (v.1.2.2 j) * (v.2.1 0 j * v.2.1 1 j) * (v.2.2 0 j * v.2.2 1 j)) := by
  let A (a : Bit) := v.1.1 (pair i a)
  let C (b : Bit) := v.1.2.1 (pair i b)
  calc
    _ = det2 (contract A (v.1.2.2 j) C) *
        (v.2.1 0 j * v.2.1 1 j) * (v.2.2 0 j * v.2.2 1 j) := by
      simp only [slice, amp, raw, first, hi_pair, lo_pair, det2, contract, bil, A, C]
      ring
    _ = _ := by rw [det_contract]; unfold A C; ring

theorem double_corner (v : Row) {c : ℂ} (nz : c ≠ 0) (h : Flat (amp .double v) c) :
    amp .double v 0 0 = c ∨ amp .double v 3 3 = c := by
  let f := amp .double v
  have eq : det2 (slice f 0 0) * det2 (slice f 1 1) =
      det2 (slice f 1 0) * det2 (slice f 0 1) := by
    simp only [f, separate]
    ring
  change (f 0 0 * f 3 0 - f 1 0 * f 2 0) * (f 0 3 * f 3 3 - f 1 3 * f 2 3) =
    (f 0 2 * f 3 2 - f 1 2 * f 2 2) * det2 (slice f 0 1) at eq
  have d : Flat f c := h
  rw [d 3 0 (by decide), d 1 0 (by decide), d 2 0 (by decide), d 0 3 (by decide),
    d 1 3 (by decide), d 2 3 (by decide), d 0 2 (by decide), d 3 2 (by decide),
    d 1 2 (by decide), d 2 2 (by decide), sub_self, zero_mul] at eq
  have prod : (f 0 0 - c) * (f 3 3 - c) * (c*c) = 0 := by
    convert eq using 1
    ring
  exact (mul_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right (mul_ne_zero nz nz))).imp
    sub_eq_zero.mp sub_eq_zero.mp

theorem corner (m : Mode) (v : Row) {c : ℂ} (nz : c ≠ 0) (h : Flat (amp m v) c)
    (sum : amp m v 0 0 + amp m v 3 3 = rootTwo * c) :
    amp m v 0 0 = c ∨ amp m v 3 3 = c := by
  cases m
  · exact single_corner v nz h sum
  · exact double_corner v nz h

theorem regular_mass {x y c : ℂ} (total : x+y = rootTwo * c) (hit : x = c ∨ y = c) :
    ‖x‖^2 + ‖y‖^2 = (1 + (Real.sqrt 2 - 1)^2) * ‖c‖^2 := by
  have small (w : ℂ) (h : c + w = rootTwo * c) :
      ‖w‖ = (Real.sqrt 2 - 1) * ‖c‖ := by
    have e : w = ((↑(Real.sqrt 2 - 1) : ℂ)) * c := by
      rw [Complex.ofReal_sub, Complex.ofReal_one]
      unfold rootTwo at h
      linear_combination h
    have s : 0 ≤ Real.sqrt 2 - 1 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s]
  rcases hit with rfl | rfl
  · rw [small y total]; ring
  · rw [add_comm] at total
    rw [small x total]; ring

theorem regular_strict : 1 + (Real.sqrt 2 - 1)^2 < (3:ℝ)/2 := by
  have a := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have b : 5/4 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  nlinarith

end RingRows

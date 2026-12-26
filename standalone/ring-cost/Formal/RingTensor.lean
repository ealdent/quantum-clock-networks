import Formal.RingCorners
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity

/-!
Quantitative obstruction for the two reduced Bell networks in Ring Cost.
The probabilities are sums of squared *complex* contractions. The row
indices of the local square roots are independent for each physical input.
No rank-one assumption is made at an internal protocol vertex.
-/
noncomputable section
namespace RingTensor
open RingCorners

abbrev Bit := Fin 2
abbrev Four := Fin 4
abbrev Cell := Four × Four
abbrev Legs := Bit × Bit
abbrev Grid (K : Type*) := Four → Four → K
abbrev Vector := Bit → ℂ
abbrev Form := Block ℂ

def hi : Four → Bit := ![0,0,1,1]
def lo : Four → Bit := ![0,1,0,1]
def pair : Bit → Bit → Four := ![![0,1], ![2,3]]

@[simp] theorem hi_pair (i j : Bit) : hi (pair i j) = i := by
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem lo_pair (i j : Bit) : lo (pair i j) = j := by
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem pair_bits (x : Four) : pair (hi x) (lo x) = x := by
  fin_cases x <;> rfl

def ordinary (x y : Four) : Prop := ¬(x = 0 ∧ y = 0) ∧ ¬(x = 3 ∧ y = 3)

instance (x y : Four) : Decidable (ordinary x y) := by unfold ordinary; infer_instance

def dot (a b : Vector) : ℂ := a 0 * b 0 + a 1 * b 1

def bil (a : Vector) (b : Form) (c : Vector) : ℂ :=
  ∑ i, ∑ j, a i * b i j * c j

def sq {I : Type*} [Fintype I] (f : I → ℂ) : ℝ := ∑ i, ‖f i‖^2

def One (p : Grid ℝ) : Prop :=
  ∃ A B : Four → Bit → Vector, ∀ x y, p x y =
    sq (fun ij : Bit × Bit => dot (A x ij.1) (B y ij.2))

/-- Row x encodes ab. Column u encodes t,y, with the two outer satellite
bits both set to y. Only the endpoints know the internal bit t. -/
def Two (p : Grid ℝ) : Prop :=
  ∃ (A C : Bit → Bit → Bit → Vector) (B : Bit → Legs → Form),
    ∀ x u, p x u = sq (fun ijk : Bit × Bit × Legs =>
      bil (A (hi u) (hi x) ijk.1) (B (lo u) ijk.2.2) (C (hi u) (lo x) ijk.2.1))

/-- b is a lower bound on corner amplitudes after taking a component.
Ordinary weights are within a factor of two of 128t². -/
structure Band (p : Grid ℝ) (b t : ℝ) : Prop where
  bright : 0 < b
  unit : b ≤ 1
  live : 0 < t
  small : 4096*t < b^2
  left : 64*b^2 ≤ p 0 0
  right : 64*b^2 ≤ p 3 3
  cap : ∀ x y, p x y ≤ 1
  range : ∀ x y, ordinary x y → 64*t^2 ≤ p x y ∧ p x y ≤ 256*t^2

theorem component {I : Type*} [Fintype I] (f : I → ℂ) (i : I)
    {r : ℝ} (hr : 0 ≤ r) (h : sq f ≤ r^2) : ‖f i‖ ≤ r := by
  have a : ‖f i‖^2 ≤ sq f :=
    Finset.single_le_sum (f := fun j => ‖f j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [a.trans h]

theorem peak {I : Type*} [Fintype I] [Nonempty I] (f : I → ℂ)
    (size : (Fintype.card I : ℝ) ≤ 16) {r : ℝ} (_hr : 0 < r)
    (h : 64*r^2 ≤ sq f) : ∃ i, 2*r ≤ ‖f i‖ := by
  by_contra! low
  have bound : sq f < ∑ _ : I, (2*r)^2 := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    exact pow_lt_pow_left₀ (low i) (norm_nonneg _) (by decide)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at bound
  nlinarith only [h, bound, mul_le_mul_of_nonneg_right size (sq_nonneg (2*r))]

/-- A nearly diagonal 3 by 3 subtable cannot have rank at most two. -/
theorem three_rows (M : Grid ℂ) (rank : TwoTerms M)
    {b t : ℝ} (hb : 0 < b) (ht : 0 < t) (tiny : 4096*t < b^2)
    (h₀ : 2*b ≤ ‖M 0 0‖) (h₁ : 2*b ≤ ‖M 3 3‖) (hj : 2*t ≤ ‖M 1 1‖)
    (cap : ∀ i j, ‖M i j‖ ≤ 1)
    (off : ∀ i j, ordinary i j → ‖M i j‖ ≤ 16*t) : False := by
  have vanish := minor_zero rank 0 1 3 0 1 3
  unfold minor at vanish
  have identity : M 0 0 * M 1 1 * M 3 3 =
      M 0 0 * M 1 3 * M 3 1 + M 0 1 * M 1 0 * M 3 3 -
      M 0 1 * M 1 3 * M 3 0 - M 0 3 * M 1 0 * M 3 1 + M 0 3 * M 1 1 * M 3 0 := by
    linear_combination vanish
  have bound {x y z : ℂ} (a : ‖x‖ ≤ 16*t) (c : ‖y‖ ≤ 16*t) (d : ‖z‖ ≤ 1) :
      ‖x*y*z‖ ≤ (16*t)^2 := by
    rw [norm_mul, norm_mul, pow_two]
    exact (mul_le_of_le_one_right (by positivity) d).trans
      (mul_le_mul a c (norm_nonneg _) ((norm_nonneg _).trans a))
  have l : (2*b) * (2*t) * (2*b) ≤ ‖M 0 0 * M 1 1 * M 3 3‖ := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul h₀ hj (by positivity) (norm_nonneg _))
      h₁ (by positivity) (by positivity)
  rw [identity, mul_rotate (M 0 0) (M 1 3) (M 3 1)] at l
  have r := l.trans (norm_add_le _ _)
  have u := norm_sub_le
    (M 1 3 * M 3 1 * M 0 0 + M 0 1 * M 1 0 * M 3 3 - M 0 1 * M 1 3 * M 3 0)
    (M 0 3 * M 1 0 * M 3 1)
  have v := norm_sub_le
    (M 1 3 * M 3 1 * M 0 0 + M 0 1 * M 1 0 * M 3 3) (M 0 1 * M 1 3 * M 3 0)
  have w := norm_add_le (M 1 3 * M 3 1 * M 0 0) (M 0 1 * M 1 0 * M 3 3)
  linarith only [r, u, v, w, mul_lt_mul_of_pos_right tiny ht, sq_nonneg t,
    bound (off 1 3 (by decide)) (off 3 1 (by decide)) (cap 0 0),
    bound (off 0 1 (by decide)) (off 1 0 (by decide)) (cap 3 3),
    bound (off 0 1 (by decide)) (off 1 3 (by decide)) (cap 3 0),
    bound (off 0 3 (by decide)) (off 1 0 (by decide)) (cap 3 1),
    bound (off 0 3 (by decide)) (off 1 1 (by decide)) (cap 3 0)]

theorem no_one {p : Grid ℝ} {b t : ℝ} (band : Band p b t) (one : One p) : False := by
  obtain ⟨A, B, E⟩ := one
  let f (x y : Four) (ij : Bit × Bit) := dot (A x ij.1) (B y ij.2)
  have size : (Fintype.card (Bit × Bit) : ℝ) ≤ 16 := by norm_num [Bit]
  obtain ⟨i, hi⟩ := peak (f 0 0) size band.bright ((band.left).trans_eq (E 0 0))
  obtain ⟨j, hj⟩ := peak (f 3 3) size band.bright ((band.right).trans_eq (E 3 3))
  obtain ⟨k, hk⟩ := peak (f 1 1) size band.live
    (((band.range 1 1 (by decide)).1).trans_eq (E 1 1))
  let r : Four → Bit × Bit := ![i,k,k,j]
  let M (x y : Four) := f x y ((r x).1, (r y).2)
  have rank : TwoTerms M :=
    ⟨fun x => A x (r x).1 0, fun x => A x (r x).1 1,
      fun y => B y (r y).2 0, fun y => B y (r y).2 1, fun _ _ => rfl⟩
  apply three_rows M rank band.bright band.live band.small hi hj hk
  · intro x y
    exact component (f x y) _ (by norm_num) (by
      rw [← show p x y = sq (f x y) from E x y, one_pow]
      exact band.cap x y)
  · intro x y h
    exact component (f x y) _ (by have := band.live; positivity) (by
      rw [← show p x y = sq (f x y) from E x y]
      linarith only [(band.range x y h).2])

/-- One hub row, or a sum of two rows, sees both large contractions.
The endpoint rows may be chosen independently since their input bits differ. -/
theorem combine (B : Legs → Form) (a c a' c' : Vector) {b t : ℝ}
    (i j : Legs) (u : 2*b ≤ ‖bil a (B i) c‖) (v : 2*t ≤ ‖bil a' (B j) c'‖) :
    ∃ D : Form, b ≤ ‖bil a D c‖ ∧ t ≤ ‖bil a' D c'‖ ∧
      ∀ x y : Vector, ∀ r : ℝ, (∀ k, ‖bil x (B k) y‖ ≤ r) → ‖bil x D y‖ ≤ 2*r := by
  have alone (k : Legs) (x y : Vector) (r : ℝ) (h : ∀ n, ‖bil x (B n) y‖ ≤ r) :
      ‖bil x (B k) y‖ ≤ 2*r := by linarith [h k, norm_nonneg (bil x (B k) y)]
  by_cases gi : t ≤ ‖bil a' (B i) c'‖
  · exact ⟨B i, by linarith [norm_nonneg (bil a (B i) c)], gi, alone i⟩
  by_cases fj : b ≤ ‖bil a (B j) c‖
  · exact ⟨B j, fj, by linarith [norm_nonneg (bil a' (B j) c')], alone j⟩
  have add (x y : Vector) : bil x (B i + B j) y = bil x (B i) y + bil x (B j) y := by
    simp only [bil, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  have tri (x y : ℂ) : ‖x‖ ≤ ‖x+y‖ + ‖y‖ := by
    have h := norm_sub_le (x+y) y
    rwa [add_sub_cancel_right] at h
  refine ⟨B i + B j, ?_, ?_, ?_⟩
  · rw [add]
    linarith only [u, fj, tri (bil a (B i) c) (bil a (B j) c)]
  · rw [add, add_comm]
    linarith only [v, gi, tri (bil a' (B j) c') (bil a' (B i) c')]
  · intro x y r h
    rw [add]
    linarith [norm_add_le (bil x (B i) y) (bil x (B j) y), h i, h j]

theorem cross (A B C : Bit → Form) :
    det2 (contract (A 0) (B 0) (C 0)) * det2 (contract (A 1) (B 1) (C 1)) =
    det2 (contract (A 1) (B 0) (C 1)) * det2 (contract (A 0) (B 1) (C 0)) := by
  simp only [det_contract]
  ring

theorem product_cap {x y : ℂ} {r : ℝ} (h : ‖x‖ ≤ r) (k : ‖y‖ ≤ r) :
    ‖x*y‖ ≤ r^2 := by
  rw [norm_mul, pow_two]
  exact mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h)

theorem det_cap (M : Form) {r : ℝ} (h : ∀ i j, ‖M i j‖ ≤ r) :
    ‖det2 M‖ ≤ 2*r^2 := by
  apply (norm_sub_le _ _).trans
  linarith only [product_cap (h 0 0) (h 1 1), product_cap (h 0 1) (h 1 0)]

theorem det_floor (M : Form) {b t : ℝ} (ht : 0 < t) (tiny : 4096*t < b)
    (d : b*t ≤ ‖M 0 0‖ * ‖M 1 1‖) (u : ‖M 0 1‖ ≤ 32*t) (v : ‖M 1 0‖ ≤ 32*t) :
    2*(32*t)^2 < ‖det2 M‖ := by
  have a := norm_add_le (det2 M) (M 0 1 * M 1 0)
  rw [show det2 M + M 0 1 * M 1 0 = M 0 0 * M 1 1 by unfold det2; ring, norm_mul] at a
  linarith only [mul_lt_mul_of_pos_right tiny ht, sq_nonneg t, d, a, product_cap u v]

theorem no_cross {b t : ℝ} (hb : 0 < b) (ht : 0 < t) (tiny : 4096*t < b)
    (A B C : Bit → Form)
    (l : b ≤ ‖contract (A 0) (B 0) (C 0) 0 0‖)
    (r : b ≤ ‖contract (A 1) (B 1) (C 1) 1 1‖)
    (m : t ≤ ‖contract (A 0) (B 0) (C 0) 1 1‖)
    (n : t ≤ ‖contract (A 1) (B 1) (C 1) 0 0‖)
    (h : ∀ i j a c : Bit, ordinary (pair a c) (pair i j) →
      ‖contract (A i) (B j) (C i) a c‖ ≤ 32*t) : False := by
  have l₀ := det_floor (contract (A 0) (B 0) (C 0)) ht tiny
    (mul_le_mul l m ht.le (norm_nonneg _)) (h 0 0 0 1 (by decide)) (h 0 0 1 0 (by decide))
  have l₁ := det_floor (contract (A 1) (B 1) (C 1)) ht tiny
    (by rw [mul_comm b]; exact mul_le_mul n r hb.le (norm_nonneg _))
    (h 1 1 0 1 (by decide)) (h 1 1 1 0 (by decide))
  have h₀ := det_cap (contract (A 1) (B 0) (C 1)) (r := 32*t)
    (fun a c => h 1 0 a c ⟨fun z => (by decide : pair 1 0 ≠ 0) z.2,
      fun z => (by decide : pair 1 0 ≠ 3) z.2⟩)
  have h₁ := det_cap (contract (A 0) (B 1) (C 0)) (r := 32*t)
    (fun a c => h 0 1 a c ⟨fun z => (by decide : pair 0 1 ≠ 0) z.2,
      fun z => (by decide : pair 0 1 ≠ 3) z.2⟩)
  have eq := congrArg norm (cross A B C)
  rw [norm_mul, norm_mul] at eq
  exact (ne_of_gt (mul_lt_mul_of_nonneg_of_pos (h₀.trans_lt l₀) (h₁.trans_lt l₁).le
    (norm_nonneg _) (lt_trans (by positivity) l₁))) eq

theorem no_two {p : Grid ℝ} {b t : ℝ} (band : Band p b t) (two : Two p) : False := by
  obtain ⟨A, C, B, E⟩ := two
  let f (x u : Four) (ijk : Bit × Bit × Legs) :=
    bil (A (hi u) (hi x) ijk.1) (B (lo u) ijk.2.2) (C (hi u) (lo x) ijk.2.1)
  have size : (Fintype.card (Bit × Bit × Legs) : ℝ) ≤ 16 := by norm_num [Bit, Legs]
  obtain ⟨i, vi⟩ := peak (f 0 0) size band.bright ((band.left).trans_eq (E 0 0))
  obtain ⟨j, vj⟩ := peak (f 3 3) size band.bright ((band.right).trans_eq (E 3 3))
  obtain ⟨k, vk⟩ := peak (f 3 0) size band.live
    (((band.range 3 0 (by decide)).1).trans_eq (E 3 0))
  obtain ⟨l, vl⟩ := peak (f 0 3) size band.live
    (((band.range 0 3 (by decide)).1).trans_eq (E 0 3))
  let I : Bit → Bit → Bit × Bit × Legs := ![![i,k], ![l,j]]
  let U (a x : Bit) := A a x (I a x).1
  let V (a x : Bit) := C a x (I a x).2.1
  obtain ⟨D, d₀, d₁, de⟩ := combine (B 0) (U 0 0) (V 0 0) (U 0 1) (V 0 1)
    (b := b) (t := t) i.2.2 k.2.2 vi vk
  obtain ⟨F, e₁, e₀, fe⟩ := combine (B 1) (U 1 1) (V 1 1) (U 1 0) (V 1 0)
    (b := b) (t := t) j.2.2 l.2.2 vj vl
  have tiny : 4096*t < b := by nlinarith [band.bright, band.unit, band.small]
  apply no_cross band.bright band.live tiny U ![D,F] V d₀ e₁ d₁ e₀
  intro a y x z h
  have all (w : Legs) : ‖bil (U a x) (B y w) (V a z)‖ ≤ 16*t := by
    have sm : sq (f (pair x z) (pair a y)) ≤ (16*t)^2 := by
      rw [← show p (pair x z) (pair a y) = sq (f (pair x z) (pair a y)) from E _ _]
      linarith only [(band.range _ _ h).2]
    have d := component _ ((I a x).1,(I a z).2.1,w) (by have := band.live; positivity) sm
    simpa only [f, hi_pair, lo_pair] using d
  rw [show 32*t = 2*(16*t) by ring]
  fin_cases y
  · exact de _ _ _ all
  · exact fe _ _ _ all

theorem forbidden {p : Grid ℝ} {b t : ℝ} (band : Band p b t) : ¬ (One p ∨ Two p) :=
  fun h => h.elim (no_one band) (no_two band)

end RingTensor

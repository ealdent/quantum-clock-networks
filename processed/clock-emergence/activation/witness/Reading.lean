import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Finset
namespace ClockSign

/-- A stationary flow across a cut in any finite graph vanishes. -/
theorem cut {V : Type} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (skew : ∀ i j, J i j = -J j i)
    (row : ∀ i, ∑ j, J i j = 0) (B : Finset V) :
    ∑ i ∈ B, ∑ j ∈ Bᶜ, J i j = 0 := by
  have h : (∑ i ∈ B, ∑ j ∈ B, J i j) = -(∑ i ∈ B, ∑ j ∈ B, J i j) := by
    conv => lhs; rw [sum_comm]
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    exact sum_congr rfl fun j _ => skew j i
  have h₁ : (∑ i ∈ B, ∑ j ∈ B, J i j) + (∑ i ∈ B, ∑ j ∈ Bᶜ, J i j) = 0 := by
    rw [← sum_add_distrib]
    exact sum_eq_zero (fun i _ => by rw [sum_add_sum_compl, row])
  linarith

private theorem dot_le {x y r a b c : ℝ}
    (hr : 0 ≤ r) (hc : 0 ≤ c) (h : x^2+y^2 ≤ r^2) (k : a^2+b^2 ≤ c^2) :
    x*a+y*b ≤ r*c := by
  have p : (x*a+y*b)^2 ≤ (r*c)^2 := by
    nlinarith only [sq_nonneg (x*b-y*a),
      mul_le_mul h k (add_nonneg (sq_nonneg a) (sq_nonneg b)) (sq_nonneg r)]
  nlinarith only [p, mul_nonneg hr hc]

theorem sum_disk {I : Type} (x y r : I → ℝ) (s : Finset I)
    (hr : ∀ i, 0 ≤ r i) (h : ∀ i, (x i)^2+(y i)^2 ≤ (r i)^2) :
    (∑ i ∈ s, x i)^2 + (∑ i ∈ s, y i)^2 ≤ (∑ i ∈ s, r i)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    have k := dot_le (hr a) (sum_nonneg (s := s) (fun i _ => hr i)) (h a) ih
    nlinarith only [ih, h a, k]

def x (a c : ℝ) := a^2+c^2
def dot (a b c d : ℝ) := a*b+c*d
def det (a b c d : ℝ) := a*d-b*c
def wt (z a b c d : ℝ) := (1+z)/2*x a c+(1-z)/2*x b d
def bias (z a b c d : ℝ) := (1+z)/2*x a c-(1-z)/2*x b d
def score (z a b c d : ℝ) :=
  ((1+z)/2*a+(1-z)/2*d)^2+(1-z^2)/4*(b+c)^2
def quad (z a b c d : ℝ) :=
  z*((1+z)*a*c+(1-z)*b*d)-(1-z^2)*(a*b-c*d)

theorem area_disk (a b c d g : ℝ) (hg : g^2 = 1) :
    (g*dot a b c d)^2 + (det a b c d)^2 ≤ ((x a c + x b d)/2)^2 := by
  rw [mul_pow, hg]
  unfold x dot det
  nlinarith only [sq_nonneg (a^2+c^2-(b^2+d^2))]

/-- Exact local identity, with strict slack given by the omitted quadrature. -/
theorem fidelity_identity (z s a b c d : ℝ) (hs : s^2 = 1-z^2) :
    (2*score z a b c d - wt z a b c d)^2 +
    (s*(bias z a b c d - z*det a b c d))^2 + (quad z a b c d)^2 =
    (wt z a b c d)^2 := by
  rw [mul_pow s, hs]
  unfold score wt bias det quad x
  ring

variable {I : Type} [Fintype I] (a b c d g : I → ℝ)
  (left : ∑ i, x (a i) (c i) = 1) (right : ∑ i, x (b i) (d i) = 1)
  (guess : ∀ i, (g i)^2 = 1)

include left right guess in
theorem form_disk :
    (∑ i, g i*dot (a i) (b i) (c i) (d i))^2 +
    (∑ i, det (a i) (b i) (c i) (d i))^2 ≤ 1 := by
  have h := sum_disk
    (fun i => g i*dot (a i) (b i) (c i) (d i))
    (fun i => det (a i) (b i) (c i) (d i))
    (fun i => (x (a i) (c i) + x (b i) (d i))/2) univ
    (fun i => by unfold x; exact div_nonneg (add_nonneg
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))) (by norm_num))
    (fun i => area_disk _ _ _ _ _ (guess i))
  simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, left, right] at h
  linarith only [h]

include left right in
theorem fidelity_disk (z s : ℝ) (lo : 0 ≤ z) (hi : z ≤ 1) (hs : s^2 = 1-z^2) :
    (2*(∑ i, score z (a i) (b i) (c i) (d i)) - 1)^2 +
    (s*(z-z*(∑ i, det (a i) (b i) (c i) (d i))))^2 ≤ 1 := by
  have hw : ∑ i, wt z (a i) (b i) (c i) (d i) = 1 := by
    unfold wt
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, left, right]
    ring
  have hb : ∑ i, bias z (a i) (b i) (c i) (d i) = z := by
    unfold bias
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, left, right]
    ring
  have h := sum_disk
    (fun i => 2*score z (a i) (b i) (c i) (d i)-wt z (a i) (b i) (c i) (d i))
    (fun i => s*(bias z (a i) (b i) (c i) (d i)-z*det (a i) (b i) (c i) (d i)))
    (fun i => wt z (a i) (b i) (c i) (d i)) univ
    (fun i => by
      unfold wt x
      exact add_nonneg
        (mul_nonneg (by linarith only [lo]) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        (mul_nonneg (by linarith only [hi]) (add_nonneg (sq_nonneg _) (sq_nonneg _))))
    (fun i => by
      have v := fidelity_identity z s (a i) (b i) (c i) (d i) hs
      linarith only [v,sq_nonneg (quad z (a i) (b i) (c i) (d i))])
  rw [sum_sub_distrib, ← mul_sum, hw, ← mul_sum, sum_sub_distrib, ← mul_sum, hb,
      one_pow] at h
  exact h

include left right guess in
theorem tradeoff (z s t : ℝ) (lo : 0 ≤ z) (hi : z ≤ 1)
    (hs : s^2 = 1-z^2) (ht : 0 ≤ t)
    (norm : t^2 + (∑ i, g i*dot (a i) (b i) (c i) (d i))^2 = 1) :
    (2*(∑ i, score z (a i) (b i) (c i) (d i)) - 1)^2 +
    (s*z*(1-t))^2 ≤ 1 := by
  have h := form_disk a b c d g left right guess
  have k := fidelity_disk a b c d left right z s lo hi hs
  have ht1 : t ≤ 1 := by
    nlinarith only [norm,sq_nonneg (∑ i, g i*dot (a i) (b i) (c i) (d i))]
  have hle : (∑ i, det (a i) (b i) (c i) (d i)) ≤ t := by
    nlinarith only [norm,h,ht]
  have sq : (1-t)^2 ≤ (1-(∑ i, det (a i) (b i) (c i) (d i)))^2 := by
    exact pow_le_pow_left₀ (by linarith only [ht1]) (by linarith only [hle]) 2
  nlinarith only [k, mul_le_mul_of_nonneg_left sq (sq_nonneg (s*z))]

/-- First outcome before the common normalization, second by conjugating with Z. -/
theorem balanced_pair (t h : ℝ) (hn : t^2+h^2=1) :
    x 1 0 = 1 ∧ x h t = 1 ∧ dot 1 h 0 t = h ∧
    dot 1 (-h) 0 t = -h ∧ det 1 h 0 t = t ∧ det 1 (-h) 0 t = t := by
  unfold x dot det
  simp only [one_pow, zero_pow (by decide : 2 ≠ 0), add_zero, one_mul, zero_mul,
    mul_zero, sub_zero, and_true, true_and]
  linarith

/-- The output rotation acts through twice its angle on the two real quadratures. -/
theorem rotation (z a b c d r u : ℝ) :
    let a' := r*a-u*c
    let b' := r*b-u*d
    let c' := u*a+r*c
    let d' := u*b+r*d
    let f := 2*score z a b c d - wt z a b c d
    let k := quad z a b c d
    (2*score z a' b' c' d' - wt z a' b' c' d' = (r^2-u^2)*f - 2*r*u*k) ∧
    (quad z a' b' c' d' = 2*r*u*f + (r^2-u^2)*k) := by
  dsimp only
  unfold score wt x quad
  constructor <;> ring

#print axioms cut
#print axioms sum_disk
#print axioms area_disk
#print axioms fidelity_identity
#print axioms form_disk
#print axioms fidelity_disk
#print axioms tradeoff
#print axioms balanced_pair
#print axioms rotation
end ClockSign

namespace ClockSign
/-- Information on the activation bit traded against coherence retained in one outcome. -/
theorem branch_disk (a b c g : ℝ) (hg : g^2=1) (hc : c^2 ≤ a*b) :
    (g*(a-b)/2)^2 + c^2 ≤ ((a+b)/2)^2 := by
  rw [div_pow, mul_pow, hg]
  nlinarith only [hc]

/-- Combine arbitrary outcomes, including corrections that preserve both bit sectors. -/
theorem switch_readout {I : Type} [Fintype I] (a b c g : I → ℝ)
    (ha : ∑ i, a i = 1) (hb : ∑ i, b i = 1)
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i)
    (hg : ∀ i, (g i)^2=1) (hc : ∀ i, (c i)^2 ≤ a i*b i) :
    (∑ i, g i*(a i-b i)/2)^2 + (∑ i, c i)^2 ≤ 1 := by
  have h := sum_disk (fun i => g i*(a i-b i)/2) c (fun i => (a i+b i)/2) univ
    (fun i => div_nonneg (add_nonneg (ha0 i) (hb0 i)) (by norm_num))
    (fun i => branch_disk _ _ _ _ (hg i) (hc i))
  have hsum : ∑ i, (a i+b i)/2 = 1 := by
    simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, ha, hb]
    norm_num
  rw [hsum, one_pow] at h
  exact h

theorem perfect_record (k f : ℝ)
    (disk : (1:ℝ)^2 + k^2 ≤ 1) (hf : f ≤ (1+k)/2) : 1/2 ≤ 1-f := by
  have h : k ≤ 0 := by nlinarith only [disk]
  linarith

/-- The symmetric pair of pointer distributions saturates the disk. -/
theorem pointer_equality (u v : ℝ) (h : u^2+v^2=1) :
    ((u^2-v^2)/2 - (v^2-u^2)/2)^2 + (u*v+v*u)^2 = 1 := by
  rw [show ((u^2-v^2)/2 - (v^2-u^2)/2)^2 + (u*v+v*u)^2 = (u^2+v^2)^2 by ring,
    h,one_pow]

#print axioms branch_disk
#print axioms switch_readout
#print axioms perfect_record
#print axioms pointer_equality
end ClockSign

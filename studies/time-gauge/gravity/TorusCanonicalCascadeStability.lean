import TorusCanonicalCascadeBase

/-! # Stability after summing over every continuation of a measurement record -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Cascade
open scoped Classical InnerProductSpace BigOperators
open LatticeCharge (Site)
open AntiWick.Infinite (neutral End)
open Pair.Sample (ev IsPOVM Positive)
open Trials (Record)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000
variable {ι : Type*} {n : ℕ} {A : ι → End} {y : ↥neutral} {z : ι → ℂ} {δ : ℝ}

variable [Fintype ι]

theorem norm_balance (hA : ∑ i, star (A i) * A i = 1) (y : ↥neutral) :
    ∑ i, ‖A i y‖ ^ 2 = ‖y‖ ^ 2 := by
  have h (i : ι) : ‖A i y‖^2 = ev y (star (A i) * A i) := by
    rw [Pair.Sample.ev_eq,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    change _ = ((‖A i y‖ : ℂ)^2).re
    rw [← Complex.ofReal_pow,Complex.ofReal_re]
  simp_rw [h]
  rw [← map_sum,hA,Pair.Sample.ev_one]

/-- A comparison of probability weights, without normalization of individual branches. -/
theorem law_distance (x y : ι → ↥neutral)
    (hx : ∑ i, ‖x i‖^2 = 1) (hy : ∑ i, ‖y i‖^2 = 1) :
    ∑ i, |‖x i‖^2 - ‖y i‖^2| ≤ 2 * Real.sqrt (∑ i, ‖x i - y i‖^2) := by
  have hs (z : ι → ↥neutral) (hz : ∑ i, ‖z i‖^2 = 1) :
      ∑ i, ‖x i - y i‖ * ‖z i‖ ≤ Real.sqrt (∑ i, ‖x i-y i‖^2) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun i => ‖x i - y i‖) (fun i => ‖z i‖)
    rwa [hz,Real.sqrt_one,mul_one] at h
  rw [two_mul]
  refine le_trans ?_ (add_le_add (hs x hx) (hs y hy))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),← mul_add]
  first
  | exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)
  | rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)

/-- After two possible first steps, compare the complete later measurement laws.
The estimate costs no factor depending on the number of possible continuations. -/
theorem suffix_distance (hA : ∑ i, star (A i) * A i = 1) (n : ℕ)
    {κ : Type*} [Fintype κ] (x y : κ → ↥neutral)
    (hx : ∑ i, ‖x i‖^2 = 1) (hy : ∑ i, ‖y i‖^2 = 1) :
    ∑ i, ∑ r : Record ι n, |ev (x i) (effect A r) - ev (y i) (effect A r)| ≤
      2 * Real.sqrt (∑ i, ‖x i - y i‖^2) := by
  let C (x : κ → ↥neutral) (p : κ × Record ι n) := W A p.2 (x p.1)
  have hc (z : κ → ↥neutral) : ∑ p, ‖C z p‖^2 = ∑ i, ‖z i‖^2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => isometry hA n (z i)
  have h := law_distance (C x) (C y) ((hc x).trans hx) ((hc y).trans hy)
  have he (p : κ × Record ι n) : C x p - C y p = C (fun i => x i-y i) p :=
    (map_sub (W A p.2) _ _).symm
  simp_rw [he,hc] at h
  rw [Fintype.sum_prod_type] at h
  simp_rw [born]
  exact h

#print axioms norm_balance
#print axioms law_distance
#print axioms suffix_distance

end ADM.Quantum.Osgood.Quadratic.Canonical.Cascade

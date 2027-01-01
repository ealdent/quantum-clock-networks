import TorusQuadraticBernsteinBase

/-! # A contraction commuting with a positive effect is contractive
for its form. This argument uses no spectral calculus. -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Bernstein
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral End vacuum vacuum_unit)
open Pair
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {s c a C ε : ℝ} {u : Atlas s c} {A : Finset Site} {T P : End} {n : ℕ} {y : ℝ}

open Sample (ev Positive)
variable {B : End}

private theorem star_commute (ha : IsSelfAdjoint B) (hc : Commute P B) :
    Commute (star P) B := by
  have hh := hc.star_star
  rw [ha.star_eq] at hh
  exact hh

private theorem convex_step (ha : IsSelfAdjoint B) (hb : Positive B) (hc : Commute P B)
    (x : ↥neutral) :
    ev (P x) B - ev x B ≤ ev ((star P) (P x)) B - ev (P x) B := by
  have hL : ⟪(star P) (P x),B x⟫_ℂ = ⟪P x,B (P x)⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.mul_apply,hc.eq,ContinuousLinearMap.mul_apply]
  have hR : ⟪x,B ((star P) (P x))⟫_ℂ = ⟪P x,B (P x)⟫_ℂ := by
    rw [← ContinuousLinearMap.mul_apply,← (star_commute ha hc).eq,
      ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have h := hb (x - star P (P x))
  simp only [Sample.ev_eq,map_sub,inner_sub_left,inner_sub_right,hL,hR,Complex.sub_re] at h ⊢
  linarith only [h]

private theorem growth (ha : IsSelfAdjoint B) (hb : Positive B) (hp : ‖P‖ ≤ 1)
    (hc : Commute P B) (x : ↥neutral) (m : ℕ) :
    ev x B + m * (ev (P x) B - ev x B) ≤ ‖B‖ * ‖x‖ ^ 2 := by
  induction m generalizing x P with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero,Sample.ev_eq]
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    exact (mul_le_mul_of_nonneg_left (B.le_opNorm x) (norm_nonneg x)).trans_eq (by ring)
  | succ m ih =>
    have hx : ‖P x‖ ≤ ‖x‖ := by simpa only [one_mul] using P.le_of_opNorm_le hp x
    have hh := ih (P:=star P) (by rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint.norm_map]; exact hp) (star_commute ha hc) (P x)
    have hs := mul_le_mul_of_nonneg_left (convex_step ha hb hc x) (Nat.cast_nonneg (α:=ℝ) m)
    refine le_trans ?_ (hh.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hx 2) (norm_nonneg B)))
    rw [Nat.cast_succ]
    linarith only [hs]

/-- In the alternating sequence x, P x, P† P x, ... the B-form has
nondecreasing increments and is bounded above. -/
theorem form_contract (ha : IsSelfAdjoint B) (hb : Positive B) (hp : ‖P‖ ≤ 1)
    (hc : Commute P B) (x : ↥neutral) : ev (P x) B ≤ ev x B := by
  by_contra! h
  obtain ⟨m,hm⟩ := exists_nat_gt ((‖B‖ * ‖x‖ ^ 2 - ev x B) / (ev (P x) B - ev x B))
  have ht := (div_lt_iff₀ (sub_pos.mpr h)).mp hm
  linarith only [ht,growth ha hb hp hc x m]

private theorem form_young (ha : IsSelfAdjoint B) (hb : Positive B) (x z : ↥neutral) :
    2 * (⟪x,B z⟫_ℂ).re ≤ ev x B + ev z B := by
  have h : (⟪z,B x⟫_ℂ).re = (⟪x,B z⟫_ℂ).re := by
    rw [← show ⟪B z,x⟫_ℂ = ⟪z,B x⟫_ℂ from ha.isSymmetric _ _]
    exact inner_re_symm (𝕜:=ℂ) _ _
  have hh := hb (x-z)
  simp only [Sample.ev_eq,map_sub,inner_sub_left,inner_sub_right,Complex.sub_re,h] at hh ⊢
  linarith only [hh]

theorem weighted_norm_sq (ha : IsSelfAdjoint T) (hc : ‖T‖ ≤ 1) (n : ℕ)
    (x : Fin (n+1) → ↥neutral) :
    ‖∑ k, W T n k (x k)‖^2 ≤ ∑ k, ev (x k) (W T n k) := by
  let v := ∑ k, W T n k (x k)
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun k _ =>
    form_young (W_sa ha n k) (W_pos ha hc n k) v (x k)
  rw [← Finset.mul_sum,← Complex.re_sum,← inner_sum,
    Finset.sum_add_distrib,← map_sum,W_sum,Sample.ev_one] at hh
  have h : (⟪v,∑ k, W T n k (x k)⟫_ℂ).re = ‖v‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) v
  rw [h] at hh
  change ‖v‖^2 ≤ _
  linarith only [hh]

theorem blend_norm {P : Fin (n+1) → End} (ha : IsSelfAdjoint T) (hc : ‖T‖ ≤ 1)
    (hp : ∀ k, ‖P k‖ ≤ 1) (hcomm : ∀ k, Commute (P k) T) :
    ‖blend T n P‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),blend,ContinuousLinearMap.sum_apply]
  simp only [ContinuousLinearMap.mul_apply]
  refine (weighted_norm_sq ha hc n (fun k => P k x)).trans ?_
  refine (Finset.sum_le_sum fun k _ =>
    form_contract (W_sa ha n k) (W_pos ha hc n k) (hp k) (W_commute (hcomm k) n k) x).trans_eq ?_
  rw [← map_sum,W_sum,Sample.ev_one]

#print axioms form_contract
#print axioms weighted_norm_sq
#print axioms blend_norm

end ADM.Quantum.Osgood.Quadratic.Bernstein

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # The nonnegative half-line projection of a bounded Hermitian operator -/
noncomputable section
namespace ADM.Slice.Branch.Sharp
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 900000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {K : E →L[ℂ] E} {r : ℝ}

open scoped ContinuousFunctionalCalculus
local instance : CStarAlgebra (E →L[ℂ] E) where

/-- Real square root is zero on negative arguments. -/
private def prePlus (K : E →L[ℂ] E) : E →L[ℂ] E := cfc Real.sqrt K
private def preMinus (K : E →L[ℂ] E) : E →L[ℂ] E := cfc (fun x : ℝ => Real.sqrt (-x)) K

private theorem plus_sa (K : E →L[ℂ] E) : IsSelfAdjoint (prePlus K) := IsSelfAdjoint.cfc
private theorem minus_sa (K : E →L[ℂ] E) : IsSelfAdjoint (preMinus K) := IsSelfAdjoint.cfc

private theorem disjoint (K : E →L[ℂ] E) : preMinus K * prePlus K = 0 := by
  unfold preMinus prePlus
  rw [← cfc_mul _ _ K (by fun_prop) (by fun_prop), ← cfc_zero ℝ K]
  apply cfc_congr
  intro t _
  change Real.sqrt (-t) * Real.sqrt t = 0
  rcases le_total t 0 with ht | ht
  · rw [Real.sqrt_eq_zero_of_nonpos ht,mul_zero]
  · rw [Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr ht),zero_mul]

private theorem decompose (hk : IsSelfAdjoint K) :
    prePlus K * prePlus K - preMinus K * preMinus K = K := by
  unfold prePlus preMinus
  rw [← cfc_mul _ _ K (by fun_prop) (by fun_prop), ← cfc_mul _ _ K (by fun_prop) (by fun_prop),
    ← cfc_sub _ _ K (by fun_prop) (by fun_prop)]
  refine Eq.trans ?_ (cfc_id' ℝ K hk)
  apply cfc_congr
  intro t _
  change Real.sqrt t * Real.sqrt t - Real.sqrt (-t) * Real.sqrt (-t) = t
  rcases le_total t 0 with ht | ht
  · rw [Real.sqrt_eq_zero_of_nonpos ht,zero_mul,Real.mul_self_sqrt (neg_nonneg.mpr ht)]
    simp
  · rw [Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr ht),zero_mul,Real.mul_self_sqrt ht,sub_zero]

/-- The zero eigenspace belongs to this projection, as in the raw readout convention. -/
def cut (K : E →L[ℂ] E) : E →L[ℂ] E := (LinearMap.ker (preMinus K)).starProjection

theorem cut_projection (K : E →L[ℂ] E) : IsStarProjection (cut K) :=
  isStarProjection_starProjection (U := LinearMap.ker (preMinus K))

theorem cut_norm (K : E →L[ℂ] E) : ‖cut K‖ ≤ 1 :=
  (LinearMap.ker (preMinus K)).starProjection_norm_le

private theorem cut_plus (K : E →L[ℂ] E) : cut K * prePlus K = prePlus K := by
  refine ContinuousLinearMap.ext fun x => ?_
  change (LinearMap.ker (preMinus K)).starProjection (prePlus K x) = prePlus K x
  apply Submodule.starProjection_eq_self_iff.mpr
  change (preMinus K * prePlus K) x = 0
  rw [disjoint]
  rfl

private theorem cut_minus (K : E →L[ℂ] E) : cut K * preMinus K = 0 := by
  have h : preMinus K * cut K = 0 :=
    ContinuousLinearMap.ext fun x => (LinearMap.ker (preMinus K)).starProjection_apply_mem x
  simpa only [star_mul,(cut_projection K).isSelfAdjoint.star_eq,
    (minus_sa K).star_eq,star_zero] using congrArg star h

private theorem cut_mul (hk : IsSelfAdjoint K) :
    cut K * K = prePlus K * prePlus K := by
  calc
    cut K * K = cut K * (prePlus K * prePlus K - preMinus K * preMinus K) := by
      rw [decompose hk]
    _ = _ := by rw [mul_sub,← mul_assoc,← mul_assoc,cut_plus,cut_minus,zero_mul,sub_zero]

theorem cut_commute (hk : IsSelfAdjoint K) : Commute (cut K) K := by
  have h := congrArg star (cut_mul hk)
  rw [star_mul,star_mul,(cut_projection K).isSelfAdjoint.star_eq,hk.star_eq,
    (plus_sa K).star_eq] at h
  exact (cut_mul hk).trans h.symm

private theorem square_nonneg {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (x : E) :
    0 ≤ (⟪x,(A*A) x⟫_ℂ).re := by
  have he : ⟪A x,A x⟫_ℂ = ⟪x,(A*A) x⟫_ℂ := hA.isSymmetric x (A x)
  rw [← he,inner_self_eq_norm_sq_to_K]
  change 0 ≤ ((‖A x‖:ℂ)^2).re
  rw [← Complex.ofReal_pow,Complex.ofReal_re]
  exact sq_nonneg _

theorem cut_nonneg (hk : IsSelfAdjoint K) (x : E) :
    0 ≤ (⟪cut K x,K x⟫_ℂ).re := by
  have he : ⟪cut K x,K x⟫_ℂ = ⟪x,(cut K * K) x⟫_ℂ :=
    (cut_projection K).isSelfAdjoint.isSymmetric x (K x)
  rw [he,cut_mul hk]
  exact square_nonneg (plus_sa K) x

theorem complement_nonpos (hk : IsSelfAdjoint K) (x : E) :
    (⟪(1-cut K) x,K x⟫_ℂ).re ≤ 0 := by
  have he : ⟪(1-cut K) x,K x⟫_ℂ = ⟪x,((1-cut K)*K) x⟫_ℂ :=
    (cut_projection K).one_sub.isSelfAdjoint.isSymmetric x (K x)
  have hn : (1-cut K)*K = -(preMinus K * preMinus K) := by
    rw [sub_mul,one_mul,cut_mul hk,sub_eq_iff_eq_add,add_comm,← sub_eq_add_neg,decompose hk]
  rw [he,hn,ContinuousLinearMap.neg_apply,inner_neg_right,Complex.neg_re,neg_nonpos]
  exact square_nonneg (minus_sa K) x

#print axioms cut_nonneg
#print axioms complement_nonpos
#print axioms cut_projection
#print axioms cut_norm
#print axioms cut_commute
end ADM.Slice.Branch.Sharp

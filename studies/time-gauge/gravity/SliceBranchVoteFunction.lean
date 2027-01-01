import SliceBranchVoteScalar
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

/-! # Scalar functional calculus for the finite vote -/
noncomputable section
namespace ADM.Slice.Branch.Vote
open Quantum Quantum.Osgood.Pair Quantum.AntiWick.Infinite
open Finset
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1350000

open scoped ContinuousFunctionalCalculus
namespace Functional
variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A]
  [IsometricContinuousFunctionalCalculus ℝ A IsSelfAdjoint] {K : A} {n : ℕ}

def yes (K : A) : A := (1/2:ℝ) • (1+K)
def no (K : A) : A := (1/2:ℝ) • (1-K)

def binomial (K : A) (n : ℕ) : A :=
  ∑ k ∈ nonnegative n, n.choose k.val • (yes K ^ k.val * no K ^ (n-k.val))

private theorem yes_cfc (hk : IsSelfAdjoint K) :
    cfc (fun x : ℝ => (1/2:ℝ)*(1+x)) K = yes K := by
  rw [cfc_const_mul _ _ K (by fun_prop),cfc_add K _ _ (by fun_prop) (by fun_prop),
    cfc_const_one ℝ K hk,cfc_id' ℝ K hk,yes]

private theorem no_cfc (hk : IsSelfAdjoint K) :
    cfc (fun x : ℝ => (1/2:ℝ)*(1-x)) K = no K := by
  rw [cfc_const_mul _ _ K (by fun_prop),cfc_sub _ _ K (by fun_prop) (by fun_prop),
    cfc_const_one ℝ K hk,cfc_id' ℝ K hk,no]

private theorem mass_cfc (hk : IsSelfAdjoint K) (k : Fin (n+1)) :
    cfc (mass n k) K = n.choose k.val • (yes K ^ k.val * no K ^ (n-k.val)) := by
  unfold mass
  rw [cfc_smul _ _ K (by fun_prop),cfc_mul _ _ K (by fun_prop) (by fun_prop),
    cfc_pow _ _ K (by fun_prop) hk,cfc_pow _ _ K (by fun_prop) hk,yes_cfc hk,no_cfc hk]

theorem effect_eq (hk : IsSelfAdjoint K) (n : ℕ) :
    binomial K n = cfc (probability n) K := by
  rw [binomial,probability,cfc_sum _ _ _ (fun i _ => (mass_continuous n i).continuousOn)]
  exact sum_congr rfl fun k _ => (mass_cfc hk k).symm

theorem defect_eq (hk : IsSelfAdjoint K) (n : ℕ) :
    binomial K n - binomial K n ^ 2 =
      cfc (fun x : ℝ => probability n x - probability n x ^ 2) K := by
  have h := probability_continuous n
  rw [effect_eq hk,cfc_sub _ _ K h.continuousOn (h.pow 2).continuousOn,
    cfc_pow _ _ K h.continuousOn hk]

theorem defect_at (hk : IsSelfAdjoint K) (n : ℕ) {x : ℝ} (hx : x ∈ spectrum ℝ K) :
    probability n x - probability n x ^ 2 ≤ ‖binomial K n - binomial K n ^ 2‖ := by
  rw [defect_eq hk]
  have h := probability_continuous n
  have he := norm_apply_le_norm_cfc (fun t : ℝ => probability n t - probability n t ^ 2)
    K hx (h.sub (h.pow 2)).continuousOn hk
  exact (Real.le_norm_self (probability n x - probability n x ^ 2)).trans he

theorem in_range (hk : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1)
    {x : ℝ} (hx : x ∈ spectrum ℝ K) : |x| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (IsometricContinuousFunctionalCalculus.norm_spectrum_le K hx hk).trans hc

theorem defect_le (hk : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (n : ℕ) :
    ‖binomial K n - binomial K n ^ 2‖ ≤ 1/4 := by
  rw [defect_eq hk]
  refine norm_cfc_le (by norm_num) fun x hx => ?_
  change ‖probability n x - probability n x ^ 2‖ ≤ 1/4
  rw [Real.norm_eq_abs,abs_le]
  obtain ⟨hl,hu⟩ := probability_range n (in_range hk hc hx)
  constructor <;> nlinarith only [hl,hu,sq_nonneg (probability n x - 1/2)]


theorem extreme (hk : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (hn : 0 < n)
    (he : binomial K n ^ 2 = binomial K n) : K ^ 2 = 1 := by
  have he' : ‖binomial K n - binomial K n ^ 2‖ = 0 := by rw [he,sub_self,norm_zero]
  refine (cfc_pow_id (R:=ℝ) K 2 hk).symm.trans ?_
  refine Eq.trans ?_ (cfc_const_one ℝ K hk)
  apply cfc_congr
  intro x hx
  change x^2 = 1
  have h : |x| = 1 := by
    apply (in_range hk hc hx).eq_of_not_lt
    intro hlt
    obtain ⟨h₁,h₂⟩ := interior hn hlt
    have hp := mul_pos h₁ (sub_pos.mpr h₂)
    exact (lt_irrefl (0:ℝ)) ((show 0 < probability n x - probability n x ^ 2 by
      linarith only [hp]).trans_le ((defect_at hk n hx).trans_eq he'))
  rw [← sq_abs,h,one_pow]

theorem idempotent_iff (hk : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (hn : 0 < n) :
    binomial K n ^ 2 = binomial K n ↔ K ^ 2 = 1 := by
  refine ⟨extreme hk hc hn,fun he => ?_⟩
  rw [← sub_eq_zero,← neg_sub,defect_eq hk,neg_eq_zero]
  refine Eq.trans ?_ (cfc_const_zero ℝ K)
  apply cfc_congr
  intro x hx
  have heq : cfc (fun t : ℝ => t^2 - 1) K = 0 := by
    rw [cfc_sub _ _ K (by fun_prop) (by fun_prop),cfc_pow_id K 2 hk,
      cfc_const_one ℝ K hk,he,sub_self]
  have h := norm_apply_le_norm_cfc (fun t : ℝ => t^2 - 1) K hx (by fun_prop) hk
  rw [heq,norm_zero,norm_le_zero_iff] at h
  change probability n x - probability n x ^ 2 = 0
  rw [endpoints hn (sub_eq_zero.mp h),sub_self]

#print axioms idempotent_iff
#print axioms effect_eq
#print axioms defect_at
#print axioms defect_le
end Functional
end ADM.Slice.Branch.Vote

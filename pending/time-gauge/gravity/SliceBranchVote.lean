import SliceBranchVoteFunction
import SliceBranchSharpBase

/-! # An unsharpness floor, and the exact exception for an extremal meter -/
noncomputable section
namespace ADM.Slice.Branch.Vote
open Quantum Quantum.Osgood.Pair Quantum.AntiWick.Infinite
open Finset
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 450000

variable {K : AntiWick.Infinite.End} {n : ℕ}

open scoped ContinuousFunctionalCalculus
local instance : CStarAlgebra AntiWick.Infinite.End where

def effect (K : AntiWick.Infinite.End) (n : ℕ) : AntiWick.Infinite.End :=
  Sample.event K n (nonnegative n)

theorem commutes (hk : IsSelfAdjoint K) (n : ℕ) :
    Commute (Sharp.cut K) (effect K n) := by
  have hc := Sharp.cut_commute hk
  have hy : Commute (Sharp.cut K) (Sample.yes K) :=
    ((Commute.one_right _).add_right hc).smul_right _
  have hz : Commute (Sharp.cut K) (Sample.no K) :=
    ((Commute.one_right _).sub_right hc).smul_right _
  refine Commute.sum_right (nonnegative n) (Sample.measurement K n) _ fun k _ => ?_
  exact ((hy.pow_right k.val).mul_right (hz.pow_right (n-k.val))).smul_right _

private theorem effect_eq (K : AntiWick.Infinite.End) (n : ℕ) :
    effect K n = Functional.binomial K n := by
  simp only [effect,Sample.event,Sample.measurement,Sample.effect,Sample.yes,Sample.no,
    Functional.binomial,Functional.yes,Functional.no,Complex.coe_smul]

theorem selfadjoint (hk : IsSelfAdjoint K) (n : ℕ) : IsSelfAdjoint (effect K n) := by
  rw [IsSelfAdjoint,effect,Sample.event,star_sum]
  exact Finset.sum_congr rfl fun k _ => Sample.effect_sa hk n k.val

theorem defect_at (hk : IsSelfAdjoint K) (n : ℕ) {x : ℝ} (hx : x ∈ spectrum ℝ K) :
    probability n x - probability n x ^ 2 ≤ ‖effect K n - effect K n ^ 2‖ := by
  rw [effect_eq]
  exact Functional.defect_at hk n hx

theorem defect_le (hk : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (n : ℕ) :
    ‖effect K n - effect K n ^ 2‖ ≤ 1/4 := by
  rw [effect_eq]
  exact Functional.defect_le hk hc n

private theorem not_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K : E →L[ℂ] E}
    (hz : ∀ ε : ℝ, 0 < ε → ∃ x : E, ‖x‖ = 1 ∧ ‖K x‖ < ε) :
    ¬IsUnit K := by
  rintro ⟨u,hu⟩
  let B : E →L[ℂ] E := ↑(u⁻¹)
  have hB : B * K = 1 := by rw [← hu]; exact u.inv_val
  have hp : 0 < ‖B‖ + 1 := by positivity
  obtain ⟨x,hx,he⟩ := hz (1 / (‖B‖+1)) (by positivity)
  have h := B.le_opNorm (K x)
  rw [← ContinuousLinearMap.mul_apply,hB,ContinuousLinearMap.one_apply,hx] at h
  have h' := (lt_div_iff₀ hp).mp he
  nlinarith only [h,h',norm_nonneg (K x)]

theorem zero_mem (hz : ∀ ε : ℝ, 0 < ε → ∃ x : Sample.Hilbert, ‖x‖ = 1 ∧ ‖K x‖ < ε) :
    (0 : ℝ) ∈ spectrum ℝ K := by
  rw [spectrum.zero_mem_iff]
  exact not_unit (K:=K) hz

/-- The contraction hypothesis is unnecessary for the lower bound. -/
theorem defect_lower (hk : IsSelfAdjoint K) (h0 : (0:ℝ) ∈ spectrum ℝ K) (hn : 0 < n) :
    3/16 ≤ ‖effect K n - effect K n ^ 2‖ := by
  obtain ⟨hl,hu⟩ := at_zero hn
  refine le_trans ?_ (defect_at hk n h0)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hu)
    (show 0 ≤ probability n 0 - 1/4 by linarith only [hl])]

theorem defect (hk : IsSelfAdjoint K) (_hc : ‖K‖ ≤ 1)
    (hz : ∀ ε : ℝ, 0 < ε → ∃ x : Sample.Hilbert, ‖x‖ = 1 ∧ ‖K x‖ < ε) (hn : 0 < n) :
    3/16 ≤ ‖effect K n - effect K n ^ 2‖ :=
  defect_lower hk (zero_mem hz) hn

theorem defect_odd (hk : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1)
    (hz : ∀ ε : ℝ, 0 < ε → ∃ x : Sample.Hilbert, ‖x‖ = 1 ∧ ‖K x‖ < ε) (hn : Odd n) :
    ‖effect K n - effect K n ^ 2‖ = 1/4 := by
  refine le_antisymm (defect_le hk hc n) (le_trans ?_ (defect_at hk n (zero_mem hz)))
  rw [at_zero_odd hn]
  norm_num

/-- A finite sign vote is sharp exactly for an already extremal meter. -/
theorem idempotent_iff (hk : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (hn : 0 < n) :
    effect K n ^ 2 = effect K n ↔ K ^ 2 = 1 := by
  rw [effect_eq]
  exact Functional.idempotent_iff hk hc hn

theorem extreme (hk : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (hn : 0 < n)
    (he : effect K n ^ 2 = effect K n) : K ^ 2 = 1 :=
  (idempotent_iff hk hc hn).mp he

theorem projection_iff (hk : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (hn : 0 < n) :
    IsStarProjection (effect K n) ↔ K ^ 2 = 1 := by
  rw [← idempotent_iff hk hc hn,sq]
  exact ⟨fun h => h.isIdempotentElem,fun h => ⟨h,selfadjoint hk n⟩⟩

#print axioms commutes
#print axioms projection_iff
#print axioms zero_mem
#print axioms defect
#print axioms defect_odd
#print axioms extreme
end ADM.Slice.Branch.Vote

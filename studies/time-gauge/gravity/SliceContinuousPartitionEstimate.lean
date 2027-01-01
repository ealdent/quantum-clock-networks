import SliceContinuousPartitionSplit

/-! # Finite spectral partitions with a quantitative additive error -/
noncomputable section
namespace ADM.Slice.Partition
open Filter Set
open scoped Topology ContinuousFunctionalCalculus
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  {A : E →L[ℂ] E} {K : E →L[ℂ] H} {a b d t q C ε : ℝ} {f : ℝ → ℝ}

local instance : CStarAlgebra (E →L[ℂ] E) where

variable (ha : IsSelfAdjoint A) (hC : 0 ≤ C)
  (h : ∀ t ∈ spectrum ℝ A, ∀ x, ‖K x‖ ≤ C * ‖A x - (t:ℂ) • x‖ + ε * ‖x‖)
include ha hC h

private theorem estimate (hq : 1/2 < q) (n : ℕ)
    (hd : 0 ≤ d) (hf : Continuous f) (hs : Local A f a d) (x : E) :
    ‖K (cfc f A x)‖^2 ≤ 2^n * (C * (q^n*d)+ε)^2 * ‖cfc f A x‖^2 := by
  induction n generalizing d a f with
  | zero =>
    rw [pow_zero,pow_zero,one_mul,one_mul,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hs.apply ha hf hC h x) _
  | succ n ih =>
    obtain ⟨g,m,hg,hm,hsg,hsm,e⟩ := hs.split hf hd hq
    have hq₀ : 0 ≤ q := by linarith only [hq]
    have h₁ := ih (mul_nonneg hq₀ hd) hg hsg
    have h₂ := ih (mul_nonneg hq₀ hd) hm hsm
    obtain ⟨he,hb⟩ := e x
    let L := 2^n * (C * (q^n*(q*d))+ε)^2
    have hu := add_le_add h₁ h₂
    rw [← mul_add] at hu
    have hv := hu.trans (mul_le_mul_of_nonneg_left hb (show 0 ≤ L by unfold L; positivity))
    have hw : ‖K (cfc f A x)‖ ≤ ‖K (cfc g A x)‖ + ‖K (cfc m A x)‖ := by
      rw [← he,map_add]
      exact norm_add_le _ _
    calc
      _ ≤ (‖K (cfc g A x)‖ + ‖K (cfc m A x)‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) hw _
      _ ≤ 2 * (L * ‖cfc f A x‖^2) := by
        change _ + _ ≤ L * ‖cfc f A x‖^2 at hv
        nlinarith only [hv,sq_nonneg (‖K (cfc g A x)‖ - ‖K (cfc m A x)‖)]
      _ = _ := by rw [pow_succ,pow_succ q]; unfold L; ring

/-- For a fixed depth we can shrink the overlaps to zero in the scalar estimate.
No spectral projection at a discontinuity is used. -/
theorem dyadic (hs : spectrum ℝ A ⊆ Icc a b) (hab : a ≤ b) (n : ℕ) :
    ‖K‖^2 ≤ 2^n * ((C*(b-a)) / 2^n + ε)^2 := by
  let L (q : ℝ) := 2^n * (C * (q^n*(b-a))+ε)^2
  have hv (q : ℝ) (hq : 1/2 < q) : ‖K‖^2 ≤ L q := by
    have hf : Local A (fun _ => 1) a (b-a) := by
      intro t ht _
      rw [add_sub_cancel]
      exact hs ht
    have hn : ‖K‖ ≤ Real.sqrt (L q) := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _)
      intro x hx
      have ht := estimate ha hC h hq n (sub_nonneg.mpr hab) continuous_const hf x
      rw [cfc_const_one ℝ A ha,ContinuousLinearMap.one_apply,hx,one_pow,mul_one] at ht
      exact Real.le_sqrt_of_sq_le ht
    have he : 0 ≤ L q := by unfold L; positivity
    simpa only [Real.sq_sqrt he] using pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hl : Continuous L := by unfold L; fun_prop
  have hg : ‖K‖^2 ≤ L (1/2) := ge_of_tendsto (hl.continuousWithinAt
    (s:=Ioi (1/2)) (x:=1/2)).tendsto
      (Eventually.mono self_mem_nhdsWithin (fun q hq => hv q hq))
  refine hg.trans_eq ?_
  unfold L
  rw [one_div,inv_pow,div_eq_mul_inv]
  ring

#print axioms estimate
#print axioms dyadic
end ADM.Slice.Partition

import SliceConePositive

/-! # Finite operator averaging and a bound for centered outcomes -/
noncomputable section
namespace ADM.Slice.Accuracy
open Pair Cone
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1350000

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {P : ι → Op E} {i j : ι}

theorem effect_norm (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (i : ι) : ‖P i‖ ≤ 1 := by
  let D : Resolve.Detector ι E := ⟨fun _ => 0,P,ht,hp,ha⟩
  have h := D.event_norm {i}
  rw [Resolve.Detector.event,Finset.sum_singleton] at h
  exact h

/-- Completing squares around the operator average gives the finite
operator version of the mean-square bound, without simultaneous diagonalization. -/
theorem sum_square (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (z : ι → E) :
    ‖∑ i, P i (z i)‖^2 ≤ ∑ i, (⟪z i,P i (z i)⟫_ℂ).re := by
  let y := ∑ i, P i (z i)
  have h (i : ι) : 0 ≤ (⟪z i,P i (z i)⟫_ℂ).re - (⟪P i (z i),y⟫_ℂ).re -
      ((⟪y,P i (z i)⟫_ℂ).re - (⟪y,P i y⟫_ℂ).re) := by
    have he : ⟪P i (z i),y⟫_ℂ = ⟪z i,P i y⟫_ℂ := (ha i).isSymmetric _ _
    have hx := hp i (z i - y)
    rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,← he,
      Complex.sub_re,Complex.sub_re,Complex.sub_re] at hx
    exact hx
  have ht' := Finset.sum_nonneg (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    ← Complex.re_sum,← Complex.re_sum,← Complex.re_sum,← Complex.re_sum,
    ← sum_inner,← inner_sum,← inner_sum,← ContinuousLinearMap.sum_apply,ht,
    ContinuousLinearMap.one_apply,Complex.re_sum] at ht'
  have hy : (⟪y,y⟫_ℂ).re = ‖y‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _
  change 0 ≤ (∑ i, (⟪z i,P i (z i)⟫_ℂ).re) - (⟪y,y⟫_ℂ).re -
    ((⟪y,y⟫_ℂ).re - (⟪y,y⟫_ℂ).re) at ht'
  rw [sub_self,sub_zero,hy,sub_nonneg] at ht'
  exact ht'

/-- Reversing all signs but one doubles the chosen component of a centered
average, with its mean square unchanged. -/
theorem centered_square (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (z : ι → E)
    (hz : ∑ k, P k (z k) = 0) (i : ι) :
    (2 * ‖P i (z i)‖)^2 ≤ ∑ k, (⟪z k,P k (z k)⟫_ℂ).re := by
  classical
  let u (k : ι) := if k = i then z k else -z k
  have hd : ∑ k, P k (u k) = P i (z i) + P i (z i) := by
    calc
      _ = ∑ k, ((if k = i then P i (z i) + P i (z i) else 0) - P k (z k)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases he : k = i
        · simp [u,he]
        · simp [u,he]
      _ = _ := by rw [Finset.sum_sub_distrib,hz,sub_zero]; simp
  have h := sum_square ha hp ht u
  rw [hd,← two_smul ℝ,norm_smul,Real.norm_ofNat] at h
  refine h.trans_eq (Finset.sum_congr rfl fun k _ => ?_)
  by_cases he : k = i
  · simp only [u,if_pos he]
  · simp only [u,if_neg he,map_neg,inner_neg_left,inner_neg_right,neg_neg]

#print axioms effect_norm
#print axioms sum_square
#print axioms centered_square
end ADM.Slice.Accuracy

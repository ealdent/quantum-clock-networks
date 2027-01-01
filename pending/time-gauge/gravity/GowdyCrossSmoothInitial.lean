import GowdyCrossStrip

/-! # A uniform first-order estimate for periodic initial data -/
noncomputable section
namespace ADM.Gowdy.Cross.Char
open Filter Set Real
open scoped Topology
set_option maxHeartbeats 780000
set_option maxRecDepth 2600


theorem segment_error {f g : ℝ → ℝ} {a b c D : ℝ}
    (hf : ∀ t ∈ uIcc a b, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ uIcc a b, |g t - D| ≤ c) :
    |f b - f a - (b-a)*D| ≤ c * |b-a| := by
  have h (t) (ht : t ∈ uIcc a b) :
      HasDerivWithinAt (fun z => f z - z*D) (g t - D) (uIcc a b) t := by
    have hd := (hasDerivAt_id' t).mul_const D
    rw [one_mul] at hd
    exact ((hf t ht).sub hd).hasDerivWithinAt
  have he := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le h
    (fun t ht => (Real.norm_eq_abs _).trans_le (hg t ht)) left_mem_uIcc right_mem_uIcc
  rwa [Real.norm_eq_abs,Real.norm_eq_abs,
    show f b - b*D - (f a - a*D) = f b - f a - (b-a)*D by ring] at he

private theorem derivative_periodic {f : ℝ → ℝ} (hp : Function.Periodic f (2*π)) :
    Function.Periodic (deriv f) (2*π) := by
  intro x
  rw [← deriv_comp_add_const, show (fun t => f (t + 2*π)) = f from funext hp]

theorem derivative_initial {f : Profile} (hf : ∀ i, ContDiff ℝ 1 (f i)) (hp : Initial f) :
    Initial (fun i => deriv (f i)) :=
  ⟨fun i => (hf i).continuous_deriv le_rfl, fun i => derivative_periodic (hp.2 i)⟩

private theorem taylor_periodic {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hp : Function.Periodic f (2*π)) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ h : ℝ in 𝓝 0, ∀ x, |f (x+h) - f x - h*deriv f x| ≤ c * |h| := by
  let J := Icc (-1:ℝ) (2*π+1)
  have hJ : IsCompact J := isCompact_Icc
  obtain ⟨δ,hδ,hcont⟩ := Metric.uniformContinuousOn_iff.mp
    (hJ.uniformContinuousOn_of_continuous (hf.continuous_deriv le_rfl).continuousOn) c hc
  refine Metric.eventually_nhds_iff.mpr ⟨min 1 δ,lt_min zero_lt_one hδ,?_⟩
  intro h hh x
  rw [Real.dist_eq,sub_zero] at hh
  have ht : Function.Periodic (fun z => f (z+h) - f z - h*deriv f z) (2*π) := by
    intro z
    dsimp only
    rw [add_right_comm z (2*π) h, hp (z+h), hp z, derivative_periodic hp z]
  obtain ⟨y,hy,he⟩ := ht.exists_mem_Ico₀ Real.two_pi_pos x
  change f (x+h) - f x - h*deriv f x = f (y+h) - f y - h*deriv f y at he
  rw [he]
  have h1 := abs_lt.mp (lt_min_iff.mp hh).1
  have hyJ : y ∈ J := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hhJ : y+h ∈ J := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hbound (t : ℝ) (ht : t ∈ uIcc y (y+h)) : |deriv f t - deriv f y| ≤ c := by
    have hty := abs_sub_left_of_mem_uIcc ht
    rw [add_sub_cancel_left] at hty
    rw [← Real.dist_eq]
    exact (hcont t (uIcc_subset_Icc hyJ hhJ ht) y hyJ
      ((Real.dist_eq t y).trans_lt (hty.trans_lt (lt_min_iff.mp hh).2))).le
  simpa only [add_sub_cancel_left] using
    segment_error (fun t _ => (hf.differentiable le_rfl t).hasDerivAt) hbound

theorem taylor_initial {f : Profile} (hf : ∀ i, ContDiff ℝ 1 (f i)) (hp : Initial f)
    {c : ℝ} (hc : 0 < c) : ∀ᶠ h : ℝ in 𝓝 0, ∀ i x,
      |f i (x+h) - f i x - h*deriv (f i) x| ≤ c * |h| :=
  eventually_all.mpr fun i => taylor_periodic (hf i) (hp.2 i) hc

#print axioms segment_error
#print axioms derivative_initial
#print axioms taylor_initial

end ADM.Gowdy.Cross.Char

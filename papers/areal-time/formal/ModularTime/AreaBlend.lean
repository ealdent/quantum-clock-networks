import ModularTime.AreaConvention

/-! Uniform stability under positive averaging of a smooth response at
nearby frequencies. No convergence of derivatives of estimators is needed. -/
noncomputable section
namespace ModularTime.Gowdy.Dilation
open Real Set Filter Finset
open scoped Topology
set_option maxHeartbeats 1100000

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S : Set X} {f : ℝ × X → Y} {C : ℝ}

theorem near (hf : ContDiff ℝ 1 f) (hs : IsCompact S) (hc : Convex ℝ S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u ∈ Ico (0:ℝ) δ, ∀ x ∈ S, ∀ y ∈ S,
      ‖(f (u,x)-f (u,y))-(f (0,x)-f (0,y))‖ ≤ ε*‖x-y‖ := by
  have hsc := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod hs
  obtain ⟨η,hη,h⟩ := Metric.uniformContinuousOn_iff.mp
    (hsc.uniformContinuousOn_of_continuous (hf.continuous_fderiv le_rfl).continuousOn) ε hε
  refine ⟨min 1 η, by positivity, fun u hu x hx y hy => ?_⟩
  let g (z : X) := f (u,z)-f (0,z)
  let i := ContinuousLinearMap.inr ℝ ℝ X
  have hd (v : ℝ) (z : X) :
      HasFDerivAt (fun a => f (v,a)) ((fderiv ℝ f (v,z)).comp i) z :=
    ((hf.differentiable le_rfl (v,z)).hasFDerivAt).comp z (hasFDerivAt_prodMk_right v z)
  have hg (z : X) : HasFDerivAt g
      ((fderiv ℝ f (u,z)).comp i - (fderiv ℝ f (0,z)).comp i) z :=
    (hd u z).sub (hd 0 z)
  have bound (z : X) (hz : z ∈ S) : ‖fderiv ℝ g z‖ ≤ ε := by
    have hb := h (u,z) ⟨⟨hu.1, (hu.2.trans_le (min_le_left _ _)).le⟩,hz⟩
      (0,z) ⟨⟨le_rfl,zero_le_one⟩,hz⟩
      (by simp only [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg hu.1,dist_self,
        max_eq_left hu.1];exact hu.2.trans_le (min_le_right _ _))
    rw [dist_eq_norm] at hb
    rw [(hg z).fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ hε.le
    intro a
    have hm := ContinuousLinearMap.le_of_opNorm_le _ hb.le (i a)
    rw [show ‖i a‖ = ‖a‖ by simp [i,Prod.norm_def]] at hm
    exact hm
  have hm := hc.norm_image_sub_le_of_norm_fderiv_le (fun z _ => (hg z).differentiableAt)
    bound hy hx
  unfold g at hm
  rwa [show (f (u,x)-f (u,y))-(f (0,x)-f (0,y)) =
    (f (u,x)-f (0,x))-(f (u,y)-f (0,y)) by abel]

def blend {ι : Type*} [Fintype ι] (f : ℝ × X → Y) (u w : ι → ℝ) (x : X) :=
  ∑ j, w j • f (u j,x)

/-- One cutoff for all block counts, allocations and weights. -/
theorem stable (hf : ContDiff ℝ 1 f) (hs : IsCompact S) (hc : Convex ℝ S)
    (hp : 0 < C) (hinv : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ C*‖f (0,x)-f (0,y)‖) :
    ∃ δ > 0, ∀ (ι : Type*) [Fintype ι], ∀ u w : ι → ℝ, (∀ j, u j ∈ Ico (0:ℝ) δ) → (∀ j, 0 ≤ w j) →
      (∑ j, w j) = 1 → ∀ x ∈ S, ∀ y ∈ S,
      ‖x-y‖ ≤ 2*C*‖blend f u w x - blend f u w y‖ := by
  obtain ⟨δ,hδ,h⟩ := near hf hs hc (by positivity : 0 < 1/(2*C))
  refine ⟨δ,hδ,fun _ _ u w hu hw hw1 x hx y hy => ?_⟩
  let d := f (0,x)-f (0,y)
  let z := blend f u w x - blend f u w y
  have he : z-d = ∑ j, w j • ((f (u j,x)-f (u j,y))-d) := by
    unfold z blend
    simp_rw [smul_sub,sum_sub_distrib,← sum_smul,hw1,one_smul]
  have hm : ‖z-d‖ ≤ 1/(2*C)*‖x-y‖ := by
    rw [he]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ j, w j * (1/(2*C)*‖x-y‖) := by
        apply sum_le_sum
        intro j _
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw j)]
        exact mul_le_mul_of_nonneg_left (h _ (hu j) x hx y hy) (hw j)
      _ = _ := by rw [← sum_mul,hw1,one_mul]
  rw [norm_sub_rev] at hm
  have hl := (norm_sub_norm_le d z).trans hm
  field_simp at hl
  change ‖x-y‖ ≤ 2*C*‖z‖
  have hd : ‖x-y‖ ≤ C*‖d‖ := hinv x hx y hy
  linarith

end ModularTime.Gowdy.Dilation

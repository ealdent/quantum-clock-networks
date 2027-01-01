import GowdyVolumeUVShearLocal

/-! # Compact-time regularity of one sheared oscillator

The geometric vector is analytic throughout the open unit disk. The
determinant condition keeps the ratio inside that disk, so any smooth
normalized spinor curve induces a smooth Hilbert-space curve.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open scoped Topology InnerProductSpace
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200

theorem geometric_analytic {z : ℂ} (hz : ‖z‖ < 1) : AnalyticAt ℂ geometric z := by
  have hd : DifferentiableOn ℂ geometric {t : ℂ | ‖t‖ < 1} :=
    fun _ ht => (geometric_deriv ht).differentiableAt.differentiableWithinAt
  exact hd.analyticAt (continuous_norm.continuousAt.eventually (gt_mem_nhds hz))

theorem squeezed_analytic {u v : ℂ} (hd : ‖u‖^2 - ‖v‖^2 = 1) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => squeezed p.1 p.2) (u,v) := by
  have hp : 0 < ‖u‖ := by nlinarith only [hd,norm_nonneg u,sq_nonneg ‖v‖]
  have hu := norm_pos_iff.mp hp
  have hr : ‖v/u‖ < 1 := by
    rw [norm_div,div_lt_one hp]
    nlinarith only [hd,hp,norm_nonneg v]
  have h₁ : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1) (u,v) := analyticAt_fst
  have h₂ : AnalyticAt ℂ (fun p : ℂ × ℂ => p.2) (u,v) := analyticAt_snd
  have hq : AnalyticAt ℂ (fun p : ℂ × ℂ => p.2 / p.1) (u,v) := h₂.div h₁ hu
  have hg := (geometric_analytic hr).comp (f := fun p : ℂ × ℂ => p.2 / p.1) (x := (u,v)) hq
  exact (h₁.inv hu).smul hg

theorem squeezed_contDiff {u v : ℝ → ℂ} {m : WithTop ℕ∞}
    (hu : ContDiff ℝ m u) (hv : ContDiff ℝ m v)
    (hd : ∀ t, ‖u t‖^2 - ‖v t‖^2 = 1) :
    ContDiff ℝ m (fun t => squeezed (u t) (v t)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  have h : ContDiffAt ℂ m (fun p : ℂ × ℂ => squeezed p.1 p.2) (u t,v t) :=
    (squeezed_analytic (hd t)).contDiffAt
  exact (h.restrict_scalars ℝ).comp t (hu.prodMk hv).contDiffAt

private theorem compact_lip {x : ℝ → Oscillator} (hx : ContDiff ℝ 1 x) (L U : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ Icc L U, ∀ c ∈ Icc L U,
      ‖x b - x c‖ ≤ C * |b-c| := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=L) (b:=U)).exists_bound_of_continuousOn
    (hx.continuous_deriv le_rfl).continuousOn
  refine ⟨|C|,abs_nonneg _,?_⟩
  intro b hb c hc
  rw [← Real.norm_eq_abs]
  exact (convex_Icc L U).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hx.differentiable le_rfl t) (fun t ht => (hC t ht).trans (le_abs_self _)) hc hb

theorem squeezed_lip {u v : ℝ → ℂ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hd : ∀ t, ‖u t‖^2 - ‖v t‖^2 = 1) (L U : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ Icc L U, ∀ c ∈ Icc L U,
      ‖squeezed (u b) (v b) - squeezed (u c) (v c)‖ ≤ C * |b-c| :=
  compact_lip (squeezed_contDiff hu hv hd) L U

theorem SmoothSystem.contDiff {w : ℝ} {u v : ℝ → ℂ} (h : SmoothSystem w u v) :
    ContDiff ℝ 1 u ∧ ContDiff ℝ 1 v := by
  have hu : Differentiable ℝ u := fun t => (h.du t).differentiableAt
  have hv : Differentiable ℝ v := fun t => (h.dv t).differentiableAt
  have hg : Continuous (fun t : ℝ => (shearRate w t:ℂ)) :=
    Complex.continuous_ofReal.comp
      (continuous_iff_continuousAt.mpr fun t => (shearRate_deriv w t).continuousAt)
  refine ⟨contDiff_one_iff_deriv.mpr ⟨hu,?_⟩,contDiff_one_iff_deriv.mpr ⟨hv,?_⟩⟩
  · rw [funext fun t => (h.du t).deriv]
    exact ((continuous_const.mul hg).div_const 4).mul hv.continuous
  · rw [funext fun t => (h.dv t).deriv]
    exact (((continuous_const.mul hg).div_const 4).mul hu.continuous).sub
      ((continuous_const.mul ((continuous_const.mul
        (Complex.continuous_ofReal.comp Real.continuous_exp)).add
        (hg.div_const 2))).mul hv.continuous)

theorem smoothSite_C1 {k : ℝ} (hk : k ≠ 0) (a : ℝ) (n : ℕ) (z : Labels) :
    ContDiff ℝ 1 (fun b => smoothSite k a b n (ray z)) := by
  obtain ⟨hu,hv⟩ := (spin_evolves (omega_ne hk n) a z.val).contDiff
  simp only [smoothSite_ray hk]
  exact squeezed_contDiff hu hv (fun b => spin_det _ _ b z)

theorem smoothSite_lip {k : ℝ} (hk : k ≠ 0) (a L U : ℝ) (n : ℕ) (z : Labels) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ Icc L U, ∀ c ∈ Icc L U,
      ‖smoothSite k a b n (ray z) - smoothSite k a c n (ray z)‖ ≤ C * |b-c| :=
  compact_lip (smoothSite_C1 hk a n z) L U

#print axioms geometric_analytic
#print axioms squeezed_analytic
#print axioms squeezed_contDiff
#print axioms squeezed_lip
#print axioms SmoothSystem.contDiff
#print axioms smoothSite_C1
#print axioms smoothSite_lip

end ADM.Gowdy.VolumeUV

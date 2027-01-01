import TorusUncertaintySharp
import GowdyTailLaw

/-! # Strong disappearance of a remote site event with shrinking calibration -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Uncertainty
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace Real ENNReal
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000
namespace Standing
open ADM.Gowdy
open ADM.Gowdy.Weyl (H₂ Unitary₂ phase phase_norm W W_mul W₂ vacuum₂ ket₂ pair_ket₂
  fourier fourier_W)
open ADM.Gowdy.Position₂ (Config observe base)
open ADM.Gowdy.Physical (Sector Local)
open HJ.Flow.DeSitter hiding Sector
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 4096

open Position₂ (siteEvent mask_bound siteEvent_bound uniform_tail)

theorem vacuum_diffuse : ∀ᵐ z ∂(Position.born vacuum₂), z ≠ (0:ℝ × ℝ) := by
  apply Position₂.paired.vacuum_ac.ae_le
  change ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), z ≠ 0
  rw [ae_iff]
  simp

theorem vacuum_tail {a w : ℕ → ℝ} (ha : ∀ i, a i ≠ 0)
    (hw : Tendsto (fun i => w i / a i) atTop (𝓝 0)) :
    Tendsto (fun i => ‖Position.mask (ballEvent_measurable (a i) (w i)) vacuum₂‖)
      atTop (𝓝 0) := by
  let F (i : ℕ) := (ballEvent (a i) (w i)).indicator (fun _ => (1 : ℝ))
  have hF : ∀ i, AEStronglyMeasurable (F i) (Position.born vacuum₂) :=
    fun i => aestronglyMeasurable_const.indicator (ballEvent_measurable _ _)
  have hB : ∀ i, ∀ᵐ z ∂(Position.born vacuum₂), ‖F i z‖ ≤ 1 := by
    intro i
    filter_upwards with z
    by_cases h : z ∈ ballEvent (a i) (w i) <;> simp [h,F]
  have hL : ∀ᵐ z ∂(Position.born vacuum₂), Tendsto (fun i => F i z) atTop (𝓝 0) := by
    filter_upwards [vacuum_diffuse] with z hz
    have hp : 0 < Weyl.radius z := by
      unfold Weyl.radius
      by_cases h : z.1 = 0
      · have hn : z.2 ≠ 0 := fun h₂ => hz (Prod.ext h h₂)
        positivity
      positivity
    have hx := hw.pow 2
    rw [zero_pow (by norm_num : (2:ℕ) ≠ 0)] at hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx.eventually (gt_mem_nhds hp)] with i hi
    change (w i / a i)^2 < _ at hi
    rw [div_pow,div_lt_iff₀ (sq_pos_of_ne_zero (ha i)),mul_comm (Weyl.radius z)] at hi
    exact (Set.indicator_of_notMem (show z ∉ ballEvent (a i) (w i) from not_le.mpr hi) _).symm
  have h := tendsto_integral_of_dominated_convergence (f:=fun _ => (0:ℝ))
    (fun _ => (1:ℝ)) hF (integrable_const _) hB hL
  rw [integral_zero] at h
  have he (i : ℕ) : (∫ z, F i z ∂(Position.born vacuum₂)) =
      ‖Position.mask (ballEvent_measurable (a i) (w i)) vacuum₂‖^2 := by
    change (∫ z, (ballEvent (a i) (w i)).indicator (1 : (ℝ × ℝ) → ℝ) z ∂(Position.born vacuum₂)) = _
    rw [integral_indicator_one (ballEvent_measurable _ _),Measure.real,
      Position.born_apply _ (ballEvent_measurable _ _),ENNReal.toReal_ofReal (sq_nonneg _)]
  simp_rw [he] at h
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h.sqrt

/-- Local Fourier rotation at a site running out to infinity fixes every finite
    word eventually, since the reference oscillator is its own Fourier image. -/
theorem transform_limit (ψ : Sector) : Tendsto (fun i => transform i ψ) atTop (𝓝 ψ) := by
  refine Product.tendsto_of_ket Position₂.h transform (LinearIsometryEquiv.refl ℂ _) ?_ ψ
  intro f
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (Product.level f)] with i hi
  change Product.ket f = transform i (Product.ket f)
  rw [transform,Product.site_ket]
  apply congrArg Product.ket
  apply Subtype.ext
  funext j
  rw [Product.change_apply]
  by_cases hj : j ∈ ({i}:Finset ℕ)
  · rw [if_pos hj,Finset.mem_singleton.mp hj,Product.after_level f i hi]
    change Weyl.vacuum₂ = Weyl.pair fourier fourier Weyl.vacuum₂
    rw [Weyl.vacuum₂,pair_ket₂,Weyl.fourier_vacuum]
  rw [if_neg hj]

/-- A moving state is allowed if it converges in norm. -/
theorem site_vanish {a w : ℕ → ℝ} (ha : ∀ i, a i ≠ 0)
    (hw : Tendsto (fun i => w i / a i) atTop (𝓝 0))
    {x : ℕ → Sector} {y : Sector} (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun i => ‖siteEvent i (ballEvent_measurable (a i) (w i)) (x i)‖)
      atTop (𝓝 0) := by
  have hm := (vacuum_tail ha hw).const_mul ‖y‖
  rw [mul_zero] at hm
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : 0 < ε / 3 := by positivity
  filter_upwards [uniform_tail y ht,Metric.tendsto_nhds.mp hx _ ht,
    hm.eventually (gt_mem_nhds ht)] with i hi hh hk
  let T := siteEvent i (ballEvent_measurable (a i) (w i))
  have h₁ := (abs_norm_sub_norm_le (T (x i)) (T y))
  rw [← map_sub] at h₁
  have h₂ := h₁.trans (siteEvent_bound i (ballEvent_measurable (a i) (w i)) (x i - y))
  have h₃ := hi _ (ballEvent_measurable (a i) (w i))
  change ‖y‖ * ‖Position.mask (ballEvent_measurable (a i) (w i)) vacuum₂‖ < ε/3 at hk
  rw [dist_eq_norm] at hh
  change dist ‖T (x i)‖ 0 < ε
  rw [dist_eq_norm]
  rw [sub_zero,norm_norm]
  exact (sub_lt_iff_lt_add.mp ((le_abs_self _).trans_lt (h₂.trans_lt hh))).trans
    (by unfold T; linarith [le_abs_self _ |>.trans_lt h₃])

#print axioms vacuum_tail
#print axioms transform_limit
#print axioms site_vanish
end Standing
end ADM.Quantum.TorusAtlas.Uncertainty

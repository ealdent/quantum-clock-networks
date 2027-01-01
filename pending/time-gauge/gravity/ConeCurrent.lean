import ConeLocal
import Mathlib.MeasureTheory.Integral.Prod

/-! # Conservation of the polarized Klein–Gordon charge

We integrate on compact spacetime rectangles with arbitrary time
orientation. Finite speed or decay of derivatives is not required.
Uniform spatial support on each bounded time interval removes the flux.
-/
noncomputable section
namespace ADM.Cone.KG
open MeasureTheory Set Filter
open scoped Interval Topology
set_option maxHeartbeats 640000

variable {v : ℝ} {U : ℝ × ℝ → ℝ} {f g : Field}

private theorem swap_rectangle {F : Field} (h : Continuous F)
    (s t a b : ℝ) (hab : a ≤ b) :
    (∫ x in a..b, ∫ u in s..t, F (u,x)) = ∫ u in s..t, ∫ x in a..b, F (u,x) := by
  have hi : Integrable (Function.uncurry fun u x => F (u,x))
      ((volume.restrict (Ι s t)).prod (volume.restrict (Ioc a b))) := by
    rw [Measure.prod_restrict]
    have hc : IntegrableOn F (uIcc s t ×ˢ Icc a b) (volume.prod volume) :=
      h.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_Icc)
    exact hc.mono_set (Set.prod_mono uIoc_subset_uIcc Ioc_subset_Icc_self)
  simp_rw [intervalIntegral.integral_of_le hab]
  exact (intervalIntegral_integral_swap (f := fun u x => F (u,x)) hi).symm

/-- On any finite spatial interval the change in charge equals
the integrated difference of the two boundary terms. -/
theorem balance (hf : Solves v U f) (hg : Solves v U g) (s t a b : ℝ) (hab : a ≤ b) :
    (∫ x in a..b, density f g (t,x)) - (∫ x in a..b, density f g (s,x)) =
      ∫ u in s..t, flux v f g (u,b) - flux v f g (u,a) := by
  have hc := source_cont v hf.smooth hg.smooth
  have hd (u : ℝ) : Continuous (fun x => density f g (u,x)) :=
    (density_cont hf.smooth hg.smooth).comp (continuous_const.prodMk continuous_id)
  rw [← intervalIntegral.integral_sub ((hd t).intervalIntegrable _ _) ((hd s).intervalIntegrable _ _)]
  calc
    _ = ∫ x in a..b, ∫ u in s..t, source v f g (u,x) := by
      apply intervalIntegral.integral_congr
      intro x _
      have h : Continuous (fun u => source v f g (u,x)) :=
        hc.comp (continuous_id.prodMk continuous_const)
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ => density_deriv hf hg u x) (h.intervalIntegrable _ _)).symm
    _ = ∫ u in s..t, ∫ x in a..b, source v f g (u,x) := swap_rectangle hc s t a b hab
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro u _
      have h : Continuous (fun x => source v f g (u,x)) :=
        hc.comp (continuous_const.prodMk continuous_id)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => flux_deriv v hf.smooth hg.smooth u x) (h.intervalIntegrable _ _)

private theorem uniform_radius (hf : Supported f) (hg : Supported g) (s t : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ u ∈ uIcc s t, ∀ x : ℝ, R ≤ |x| → f (u,x) = 0 ∧ g (u,x) = 0 := by
  let T := max |s| |t|
  obtain ⟨A, hA⟩ := hf T
  obtain ⟨B, hB⟩ := hg T
  let R := |A| + |B| + 1
  have hR : 0 < R := by unfold R; positivity
  refine ⟨R, hR, fun u hu x hx => ?_⟩
  have h : |u| ≤ T := abs_le.mpr (uIcc_subset_Icc (abs_le.mp (le_max_left |s| |t|))
    (abs_le.mp (le_max_right |s| |t|)) hu)
  unfold R at hx
  exact ⟨hA u x h (by linarith [le_abs_self A, abs_nonneg B]),
    hB u x h (by linarith [le_abs_self B, abs_nonneg A])⟩

theorem conserved (hf : Solves v U f) (hg : Solves v U g) (t s : ℝ) :
    charge f g t = charge f g s := by
  obtain ⟨R, hR, he⟩ := uniform_radius hf.support hg.support s t
  have hq (u : ℝ) (hu : u ∈ uIcc s t) :
      (∫ x in -R..R, density f g (u,x)) = charge f g u := by
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro x hx
    have hx' : |x| < R := by
      by_contra! h
      obtain ⟨hf', hg'⟩ := he u hu x h
      exact hx (by simp [density, hf', hg'])
    exact ⟨(abs_lt.mp hx').1, (abs_lt.mp hx').2.le⟩
  have hflux (u : ℝ) (hu : u ∈ uIcc s t) (x : ℝ) (hx : R ≤ |x|) : flux v f g (u,x) = 0 := by
    obtain ⟨hf', hg'⟩ := he u hu x hx
    simp [flux, hf', hg']
  have h := balance hf hg s t (-R) R (by linarith)
  rw [hq t right_mem_uIcc, hq s left_mem_uIcc] at h
  apply sub_eq_zero.mp
  refine h.trans ?_
  have e : EqOn (fun u => flux v f g (u,R) - flux v f g (u,-R)) (fun _ => 0) (uIcc s t) := by
    intro u hu
    dsimp only
    rw [hflux u hu R (le_abs_self _), hflux u hu (-R) (by rw [abs_neg]; exact le_abs_self _), sub_zero]
  rw [intervalIntegral.integral_congr e]
  simp

#print axioms balance
#print axioms conserved
end ADM.Cone.KG

import LapsePairWindow

/-! # A nonzero weak signal on every visible phase patch -/
noncomputable section
namespace ADM.LapseShell.Dual
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open Torus TorusSpace Phase Quantum MeasureTheory Finset
open scoped Real
set_option maxRecDepth 3500
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {A : Ω → R →ₗ[ℝ] ℝ}
  {l m : R} (P : Patch l m)
variable {d : Cap.Density Ω} {κ : ℝ}
theorem charged {x : Torus.State μ F} (h : ¬ Blank P d x) (hk : κ ≠ 0) :
    0 < strength P d x κ := by
  apply abs_pos.mpr
  refine mul_ne_zero (mul_ne_zero (by norm_num) hk) ?_
  intro he
  have hz : P.c * Cap.exposure d x (l*P.w*P.w) = 0 := by rw [he,mul_zero]
  have hn : ∀ᵐ z ∂μ, 0 ≤ P.c * (Cap.smear (Cap.charge d z) (l*P.w*P.w) * ρ x z) :=
    Eventually.of_forall fun z => by
      rw [← mul_assoc]
      exact mul_nonneg (seen P d z) (sq_nonneg _)
  change P.c * (∫ z, Cap.smear _ _ * ρ x z ∂μ) = 0 at hz
  rw [← integral_const_mul,integral_eq_zero_iff_of_nonneg_ae hn
    ((Cap.density_int d x _).const_mul P.c)] at hz
  apply h
  filter_upwards [hz] with z heq hx
  change P.c * (Cap.smear (Cap.charge d z) (l*P.w*P.w) * ρ x z) = 0 at heq
  rw [← mul_assoc] at heq
  exact no_charge P d z ((mul_eq_zero.mp heq).resolve_right (sq_pos_of_pos (norm_pos_iff.mpr hx)).ne')

omit [InnerProductSpace ℂ F] in
theorem active (u : Cap.Ensemble Ω) {x : Torus.State μ F} (hx : x ≠ 0) :
    ¬ Blank P u.volume x := by
  intro h
  apply hx
  apply Lp.ext
  filter_upwards [h,Lp.coeFn_zero F 2 μ] with z hz h0
  rw [h0,Pi.zero_apply]
  by_contra hy
  have hs : ∀ᵐ y ∂Cap.ν, Cap.sample (l*P.w*P.w) y *
      (Cap.charge u.volume z).f y = 0 := by
    filter_upwards [hz hy,u.volume.nn z] with y hw hn
    by_cases hp : Cap.sample P.w y = 0
    · change eval (Cap.loc y) P.w = 0 at hp
      simp [Cap.sample,hp]
    · exact mul_eq_zero_of_right _ ((Cap.c_zero hn).mpr (hw hp))
  have he : Cap.smear (Cap.charge u.volume z) (l*P.w*P.w) = 0 := integral_eq_zero_of_ae hs
  rw [u.exact] at he
  exact (P.positive (Cap.γ_positive (u.metricAt z))).ne' (by rw [he,mul_zero])
#print axioms charged
#print axioms active

end ADM.LapseShell.Dual

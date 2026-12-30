import TensorCubicEinstein

/-! # No sharp endpoint pair even for the integrated first-order transition rule -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

def sourceRate (g : Triad) (e : Catalog) (c t : ℝ) :=
  Complex.I * size c t * ⟪(g.excited e c t).val,forcing g e c t⟫_ℂ

variable (e : Catalog) (g : Triad)

theorem sourceRate_eq (hc : c ≠ 0) (t : ℝ) :
    sourceRate g e c t = Complex.I * size c t * V g *
      (multiplier c (frequencies g) * product (frequencies g) c t) := by
  rw [sourceRate,forcing_overlap g e hc]
  ring

theorem rate_continuous (hc : c ≠ 0) : Continuous (sourceRate g e c) := by
  rw [continuous_iff_continuousAt]
  intro t
  simp_rw [show sourceRate g e c = _ from funext (sourceRate_eq e g hc)]
  exact continuousAt_const.mul (size_deriv c t).ofReal_comp.continuousAt |>.mul
    continuousAt_const |>.mul (continuousAt_const.mul (product_rate _ hc t).continuousAt)

theorem integrated (hc : c ≠ 0) (s t : ℝ) :
    (∫ r in s..t, sourceRate g e c r) =
      response c (frequencies g) (V g) t - response c (frequencies g) (V g) s := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => ?_)
    ((rate_continuous e g hc).intervalIntegrable _ _)
  rw [sourceRate_eq e g hc,← matrix_element g e hc]
  exact solution g e hc _ r

/-- The first-order interaction-picture equation, tested only against
the balanced excitations. No interpolating Hilbert vector is assumed. -/
theorem no_pair (hc : c ≠ 0) {s t : ℝ} (hne : t ≠ s) (φ ψ : fixed e) :
    ¬ ∀ g : Triad, ⟪g.excited e c t,ψ⟫_ℂ - ⟪g.excited e c s,φ⟫_ℂ =
      ∫ r in s..t, sourceRate g e c r := by
  intro h
  apply different base hc lower_pos family_cost hne
  refine (Triad.bessel e c t family family_distinct (ψ - evolution e c s t φ)).1.congr
    fun n => ?_
  rw [inner_sub_right,← (family n).evolves e c t s,LinearIsometryEquiv.inner_map_map,
    (family n).evolves,h,integrated e _ hc,family_freq]

theorem no_trajectory (hc : c ≠ 0) {s t : ℝ} (hne : t ≠ s) (ψ : ℝ → fixed e) :
    ¬ ∀ g : Triad, ∀ r ∈ Set.uIcc s t,
      HasDerivAt (fun u => ⟪g.excited e c u,ψ u⟫_ℂ) (sourceRate g e c r) r := by
  intro h
  exact no_pair e hc hne (ψ s) (ψ t) fun g =>
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (h g)
      ((rate_continuous e g hc).intervalIntegrable _ _)).symm

#print axioms rate_continuous
#print axioms integrated
#print axioms no_pair
#print axioms no_trajectory

end ADM.Quantum.HJ.TensorCubic

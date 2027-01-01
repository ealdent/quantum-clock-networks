import TorusGravitonSurveyQuietBase
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! # Scalar spectral probabilities for the actual bounded physical detector

Construct the measure by applying Riesz representation to the real
continuous functional calculus evaluated against the vector state.
-/

noncomputable section
namespace ADM.Quantum.Osgood.Pair.Survey
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusAtlas.Clip.Boundary (particles)
open AntiWick.Infinite
open AntiWick.Infinite.Packet (Labels)
open Sample (Hilbert)
open Edge (travel travel_unit)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a x t h M ε η δ : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {B : Set Hilbert}
  {y z : Hilbert} {f : Labels → ℝ}

open scoped CompactlySupported ContinuousFunctionalCalculus
namespace Spectral
open Sample (ev ev_square ev_one)
variable {K : AntiWick.Infinite.End}

/-- The complex Hilbert operator algebra already has all the inherited
norm, adjoint and completeness instances. -/
local instance : CStarAlgebra AntiWick.Infinite.End where

private def functional (hk : IsSelfAdjoint K) (y : Hilbert) :
    C_c(spectrum ℝ K,ℝ) →ₗ[ℝ] ℝ where
  toFun f := ev y (cfcHom hk f.toContinuousMap)
  map_add' f g := by
    change ev y (cfcHom hk (f.toContinuousMap + g.toContinuousMap)) = _
    rw [map_add,map_add]
  map_smul' r f := by
    change ev y (cfcHom hk (r • f.toContinuousMap)) = _
    rw [map_smul,map_smul]
    rfl

private def state (hk : IsSelfAdjoint K) (y : Hilbert) :
    C_c(spectrum ℝ K,ℝ) →ₚ[ℝ] ℝ := by
  apply PositiveLinearMap.mk₀ (functional hk y)
  intro f hf
  let g : C(spectrum ℝ K,ℝ) := ⟨fun p => Real.sqrt (f p),f.continuous.sqrt⟩
  have he : f.toContinuousMap = g ^ 2 := by
    ext p
    exact (Real.sq_sqrt (hf p)).symm
  change 0 ≤ ev y (cfcHom hk f.toContinuousMap)
  rw [he,map_pow,ev_square (cfcHom_predicate hk g)]
  exact sq_nonneg _

def law (hk : IsSelfAdjoint K) (y : Hilbert) : Measure (spectrum ℝ K) :=
  RealRMK.rieszMeasure (state hk y)

instance finite (hk : IsSelfAdjoint K) (y : Hilbert) : IsFiniteMeasure (law hk y) := by
  let g : C_c(spectrum ℝ K,ℝ) := ⟨1,HasCompactSupport.of_compactSpace _⟩
  have hs := RealRMK.rieszMeasure_le_of_eq_one (state hk y) (f:=g)
    (fun _ => zero_le_one) isCompact_univ (fun _ _ => rfl)
  exact ⟨hs.trans_lt ENNReal.ofReal_lt_top⟩

theorem integral (hk : IsSelfAdjoint K) (y : Hilbert) (f : C(spectrum ℝ K,ℝ)) :
    ∫ p, f p ∂law hk y = ev y (cfcHom hk f) := by
  let g : C_c(spectrum ℝ K,ℝ) := ⟨f,HasCompactSupport.of_compactSpace f⟩
  exact RealRMK.integral_rieszMeasure (state hk y) g

theorem mass (hk : IsSelfAdjoint K) (y : Hilbert) :
    (law hk y).real univ = ‖y‖^2 := by
  have he := integral hk y 1
  simpa [ev_one] using he

theorem centered (hk : IsSelfAdjoint K) (y : Hilbert) (r : ℝ) :
    ∫ p, ((p:ℝ)-r)^2 ∂law hk y = ‖K y - (r:ℂ) • y‖^2 := by
  let g : C(spectrum ℝ K,ℝ) := (ContinuousMap.id ℝ).restrict (spectrum ℝ K) - r • (1:C(spectrum ℝ K,ℝ))
  have h := integral hk y (g^2)
  rw [map_pow,ev_square (cfcHom_predicate hk g)] at h
  have he : cfcHom hk g = K - r • (1:AntiWick.Infinite.End) := by
    unfold g
    rw [map_sub,cfcHom_id,map_smul,map_one]
  rw [he] at h
  simpa [g,Complex.coe_smul] using h


theorem tail (hk : IsSelfAdjoint K) (y : Hilbert) (r : ℝ)
    (hδ : 0 < δ) {S : Set (spectrum ℝ K)} (hs : ∀ p ∈ S, δ ≤ |(p:ℝ)-r|) :
    δ^2 * (law hk y).real S ≤ ‖K y - (r:ℂ) • y‖^2 := by
  have hc : Continuous (fun p : spectrum ℝ K => ((p:ℝ)-r)^2) := by fun_prop
  have hi := hc.integrable_of_hasCompactSupport (μ:=law hk y)
    (HasCompactSupport.of_compactSpace _)
  rw [← centered hk y r]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg δ)).trans
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi _)
  intro p hp
  change δ ^ 2 ≤ ((p:ℝ)-r)^2
  simpa only [sq_abs] using pow_le_pow_left₀ hδ.le (hs p hp) 2

#print axioms tail
#print axioms integral
#print axioms mass
#print axioms centered
end Spectral

end ADM.Quantum.Osgood.Pair.Survey

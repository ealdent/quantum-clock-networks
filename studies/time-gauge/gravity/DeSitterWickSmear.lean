import DeSitterWickChannels

/-! # Strong limit of the switched, freely transported Einstein interaction -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open Real Filter TorusSpace
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Wick
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open HJ.TensorCubic (V)


def smear (e : Catalog) (a b c : ℝ) (f : ℝ → ℂ) : Coeffs e :=
  fun g j => ∫ r in a..b, f r * instant c r g.val j

variable (e : Catalog) (c t a b : ℝ) (f : ℝ → ℂ)

theorem smear_eq (hf : Continuous f) (g : Ordered e) :
    smear e a b c f g = ∫ r in a..b, f r • instant c r g.val := by
  funext j
  have h := (hf.smul (instant_continuous c g.val)).intervalIntegrable a b (μ := MeasureTheory.volume)
  exact ((ContinuousLinearMap.proj j : (Signs → ℂ) →L[ℂ] ℂ).intervalIntegral_comp_comm h)

theorem smear_local (hf : Continuous f) (g : Ordered e) (x : core e c t) :
    (∫ r in a..b, f r • localOp e c t (instantaneous e c r) g x) =
      localOp e c t (smear e a b c f) g x := by
  obtain ⟨L,hL⟩ := channels e c t g x
  simp only [hL,smear_eq e c a b f hf,instantaneous,← map_smul]
  exact L.intervalIntegral_comp_comm ((hf.smul (instant_continuous c g.val)).intervalIntegrable a b)

theorem continuous_local (hf : Continuous f) (g : Ordered e) (x : core e c t) :
    Continuous (fun r => f r • localOp e c t (instantaneous e c r) g x) := by
  obtain ⟨L,hL⟩ := channels e c t g x
  simp only [hL,instantaneous]
  exact hf.smul (L.continuous.comp (instant_continuous c g.val))

theorem smear_cutoff (hf : Continuous f) (s : Finset Site) (x : core e c t) :
    (∫ r in a..b, f r • interaction e c t r s x) =
      truncate e c t (smear e a b c f) s x := by
  simp only [interaction_eq,truncate,LinearMap.sum_apply,Finset.smul_sum]
  rw [intervalIntegral.integral_finset_sum (f := fun g r =>
    f r • localOp e c t (instantaneous e c r) g x)
    (fun g _ => (continuous_local e c t f hf g x).intervalIntegrable a b)]
  exact Finset.sum_congr rfl fun g _ => smear_local e c t a b f hf g x

theorem switched (hf : Continuous f) (h : Decay e (smear e a b c f)) (x : core e c t) :
    Tendsto (fun s : Finset Site => ∫ r in a..b, f r • interaction e c t r s x)
      atTop (𝓝 (act e c t (smear e a b c f) h x)) := by
  simp only [smear_cutoff e c t a b f hf]
  exact truncate_limit e c t _ h x

#print axioms smear_local
#print axioms smear_cutoff
#print axioms switched
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus

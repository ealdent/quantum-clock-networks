import SliceTimeTileBase
import SliceDrift
import SliceNoiseBase

/-! # The exact local scale law gives a regular comparison curve -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Mesh
open Pair
variable {E F : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open Quantum.TorusUnitary (Path)
variable [CompleteSpace E] [CompleteSpace F] {J : E →ₗᵢ[ℂ] F}

/-- Extend the scale law off the patch just to supply the integral on each
cell. Only equality inside the physical chart is used for calibration. -/
def scaled (A : Path F) (h : ℝ) (Y : Op F) (t : ℝ) :=
  Real.exp (2*t) • view A h Y t

def scaledRate (A : Path F) (h : ℝ) (Y : Op F) (t : ℝ) :=
  Real.exp (2*t) • velocity A h Y t + (Real.exp (2*t)*2) • view A h Y t

theorem scaled_deriv (A : Path F) (h : ℝ) (Y : Op F) (t : ℝ) :
    HasDerivAt (scaled A h Y) (scaledRate A h Y t) t := by
  have he : HasDerivAt (fun r : ℝ => Real.exp (2*r)) (Real.exp (2*t)*2) t := by
    simpa using ((hasDerivAt_id' t).const_mul 2).exp
  exact he.fun_smul (view_deriv A h Y t)

theorem scaled_rate_cont (A : Path F) (h : ℝ) (Y : Op F) :
    Continuous (scaledRate A h Y) := by
  have hc : Continuous (view A h Y) :=
    continuous_iff_continuousAt.mpr fun t => (view_deriv A h Y t).continuousAt
  have hd : Continuous (fun r : ℝ => Real.exp (2*r)) := by fun_prop
  exact (hd.smul (velocity_continuous A h Y)).add ((hd.mul continuous_const).smul hc)

theorem scaled_regular (J : E →ₗᵢ[ℂ] F) (A : Path F) (h : ℝ) {Y : Op F}
    (hs : IsSelfAdjoint Y) :
    TimeTile.Regular (fun t => compress J (scaled A h Y t))
      (fun t => compress J (scaledRate A h Y t)) := by
  refine ⟨fun t => compress_deriv J (scaled_deriv A h Y t),
    (compress J).continuous.comp (scaled_rate_cont A h Y),?_⟩
  intro t
  apply compress_selfAdjoint
  unfold scaled
  rw [IsSelfAdjoint,star_smul,star_trivial,(view_selfAdjoint A h hs t).star_eq]
#print axioms scaled_deriv
#print axioms scaled_rate_cont
#print axioms scaled_regular

end Mesh

end ADM.Slice

import GowdyVolumeUVAmpState

/-! # Strong evolution on the infinite occupation ladder

The derivative is obtained in the Hilbert norm before any component
is taken. Its coefficients therefore solve the ladder equation as an
actual square-summable vector. -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

namespace Pair
variable {w a : ℝ} (p : Pair w a)

def tangent (b : ℝ) : Oscillator :=
  p.vac b • (((1 - p.ratio b ^ 2)/2 -
    Complex.I * (w:ℂ) * (Real.exp b:ℂ) * p.ratio b) • geometricPrime (p.ratio b)) +
  (-(p.vac b * p.ratio b)/2) • geometric (p.ratio b)

theorem state_deriv (b : ℝ) : HasDerivAt p.state (p.tangent b) b :=
  (p.vac_deriv b).smul ((geometric_deriv (p.ratio_lt b)).scomp b (p.ratio_deriv b))

theorem tangent_apply (b : ℝ) (j : ℕ) :
    p.tangent b j =
      (j:ℂ)/2 * p.amp b (j-1) - ((j:ℂ)+1)/2 * p.amp b (j+1) -
        Complex.I * (j:ℂ) * (w:ℂ) * (Real.exp b:ℂ) * p.amp b j := by
  have h := ((coordinate j).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt b (p.state_deriv b)
  have he : HasDerivAt (fun t => p.amp t j) (coordinate j (p.tangent b)) b := by
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    exact ((coordinate_apply j (p.state t)).trans (p.state_apply t j)).symm
  rw [← coordinate_apply]
  exact he.unique (p.amp_deriv b j)

theorem tangent_hasSum (b : ℝ) :
    HasSum (fun j : ℕ =>
      ((j:ℂ)/2 * p.state b (j-1) - ((j:ℂ)+1)/2 * p.state b (j+1) -
        Complex.I * (j:ℂ) * (w:ℂ) * (Real.exp b:ℂ) * p.state b j) • ket j) (p.tangent b) := by
  refine (lp.hasSum_single ENNReal.ofNat_ne_top (p.tangent b)).congr_fun ?_
  intro j
  rw [p.tangent_apply,p.state_apply,p.state_apply,p.state_apply,ket,← lp.single_smul,
    smul_eq_mul,mul_one]

end Pair

#print axioms Pair.tangent
#print axioms Pair.state_deriv
#print axioms Pair.tangent_apply
#print axioms Pair.tangent_hasSum

end ADM.Gowdy.VolumeUV

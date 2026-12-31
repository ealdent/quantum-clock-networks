import SliceFluxFlatSymbol

/-! # Reconstruct the local third-order operator on arbitrary smooth data -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff Real
open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_neg freq_pos freq_sq orthogonalPartner
  mean_product phase_quarter d_sine d_cosine)
open Quantum.LocalHessian (sine cosine sine_eval cosine_eval phase)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
namespace Flat

open Tidal.Projector (cubicCoeff cubic_expand)

private theorem parts (p : Lattice) (r : ℝ) (i : I) (f : R) :
    avg (chart.d i f * sine p r) = -(p i:ℝ) * avg (f * cosine p r) := by
  have e := stokes i (f * sine p r)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,d_sine,mul_smul_comm,map_add,
    map_smul,smul_eq_mul,mul_comm (sine p r)] at e
  linarith only [e]

theorem parts_three (p : Lattice) (r : ℝ) (i j k : I) (f : R) :
    avg (sine p r * chart.d i (chart.d j (chart.d k f))) =
      (p i:ℝ) * (p j:ℝ) * (p k:ℝ) * avg (cosine p r * f) := by
  rw [mul_comm (sine p r),parts,TorusAtlas.Project.parts_cosine,parts,
    mul_comm f (cosine p r)]
  ring

/-- Constant-coefficient differential operator with the polynomial TT curl symbol. -/
def third (A : Tensor R) : Tensor R := fun i j =>
  ∑ m, ∑ n, ∑ a, ∑ b, ∑ c,
    cubicCoeff i j m n a b c • chart.d a (chart.d b (chart.d c (A m n)))

theorem third_symbol (p : Lattice) (r : ℝ) (A : Tensor R) (i j : I) :
    avg (sine p r * third A i j) = symbolRead p r A i j := by
  simp only [third,symbolRead,Finset.mul_sum,mul_smul_comm,map_sum,map_smul,
    smul_eq_mul,parts_three,cubic_expand,vector,Finset.sum_mul,mul_assoc]

theorem identify (s : ℝ) (F : Data) (b : Bool) (i j : I) :
    side b (response (flat_space s) (flat s) F) i j =
      sign b • third (side (!b) F) i j := by
  apply sub_eq_zero.mp
  apply TorusAtlas.Project.sine_zero
  intro p r
  rw [mul_sub,mul_smul_comm,map_sub,map_smul,smul_eq_mul,weak,third_symbol,sub_self]

#print axioms parts_three
#print axioms third_symbol
#print axioms identify
end Flat

/-- The time and the inverse powers of spatial frequencies drop out exactly. -/
theorem flat_response (s : ℝ) (F : Data) :
    response (flat_space s) (flat s) F = (Flat.third F.2, -Flat.third F.1) := by
  apply Prod.ext
  · funext i j
    simpa [Flat.side,Flat.sign] using Flat.identify s F false i j
  · funext i j
    simpa [Flat.side,Flat.sign] using Flat.identify s F true i j

#print axioms flat_response
end ADM.Slice.GraphFlux

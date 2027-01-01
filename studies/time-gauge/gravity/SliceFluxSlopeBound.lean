import SliceFluxActionBound

/-! # Small moving test densities have small quantum slopes -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
open Tidal.Fock (Core)
variable {F : ℝ → Data} {U : ℝ → R} {M : R}

theorem energyRoot_smul (T : R) (F : Data) (r : ℝ) :
    energyRoot T (r • F) = ‖r‖ * energyRoot T F := by
  unfold energyRoot
  rw [← test_apply,map_smul,test_apply,flux_sym,← test_apply,map_smul,test_apply,
    smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs,Real.norm_eq_abs]

theorem Vanishes.slope_sample (hf : Vanishes F) (hu : JetVariation U M)
    (h : Spacelike (U 0)) (x : Core) :
    Tendsto (fun s : ℝ => s⁻¹ • sample (U s) (F s) x) (𝓝 0) (𝓝 0) := by
  obtain ⟨C,hc⟩ := action_bound x
  have ht := (((hf.inverse hu h).advance_n hu h 3).energy hu).sqrt.const_mul C
  rw [Real.sqrt_zero,mul_zero] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [ProperNormal.jet_space h hu] with s hs
  rw [norm_smul,← energyRoot,energyRoot_smul]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hc hs _) (norm_nonneg _)
#print axioms energyRoot_smul
#print axioms Vanishes.slope_sample

end ADM.Slice.GraphFlux

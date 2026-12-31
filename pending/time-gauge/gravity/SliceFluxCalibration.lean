import SliceFluxScaleRead

/-! # Recover proper time and the signed expansion constant -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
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
open Tidal.Fock (Space)
open HJ.Flow

theorem slope_injective {c d : ℝ} (he : reciprocalSlope c = reciprocalSlope d) :
    c = d := by
  have h := congrArg (eval (0:Point)) he
  simp only [reciprocalSlope,map_smul,smul_eq_mul,map_one,mul_one,hubble] at h
  linarith

theorem time_injective (c : ℝ) {τ σ : R} (he : conformal c τ = conformal c σ) :
    τ = σ := by
  apply eval_ext
  intro z
  have h := congrArg (eval z) he
  rw [conformal_eval,conformal_eval,DeSitter.eta,DeSitter.eta] at h
  by_cases hc : hubble c = 0
  · simpa only [hc,if_pos] using h
  rw [if_neg hc,if_neg hc] at h
  have hp := (size_pos c (eval z τ)).ne'
  have hq := (size_pos c (eval z σ)).ne'
  field_simp at h
  apply mul_left_cancel₀ hc
  exact Real.exp_injective (show size c (eval z τ) = size c (eval z σ) by linarith)
#print axioms slope_injective
#print axioms time_injective

end ADM.Slice.GraphFlux.ProperNormal

import SliceFluxPatchTest

/-! # Reduction to a horizontal localized detector by reciprocity -/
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
variable {V : R} {F : Data} {x : Point} {b : R} {s : ℝ}

/-- If a test is supported in the horizontal patch, it suffices to check
    the equal-time response on that horizontal slice. -/
theorem transfer_zero (h : Spacelike T) (k : Spacelike V)
    (hc : Causal (flat_space s)) (hs : SameOn F V T)
    (hx : eval x T = s) (hne : eval x b ≠ 0)
    (hb : ∀ y, (∀ᶠ z in 𝓝 y, eval z b = 0) ∨
      (∀ᶠ z in 𝓝 y, eval z (obstruction V s F) = 0)) :
    ZeroAt (response h T F) x := by
  have he := (flat_eval s x).trans hx.symm
  apply (build_at he (extracted h F).twist_rapid).zero
  apply detect_local (F:=response h (flat s) F) (flat_space s) hne
  rw [reciprocity h (flat_space s),separated_flux hc k
    (separate_test hb hs (response h (flat s) F)),neg_zero]

#print axioms transfer_zero

end ADM.Slice.GraphFlux

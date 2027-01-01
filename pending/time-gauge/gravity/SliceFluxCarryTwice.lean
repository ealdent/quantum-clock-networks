import SliceFluxFollow

/-! # The hypersurface algebra for actual displaced tests and carried controls -/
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
open WaveSharp.Particles (H)
open Tidal.Fock (Space Core ground)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : R → Data → E} {L : H →L[ℝ] E} {x : Core}


/-- Move once along M,X, carry N,Y and the detector, then move again. -/
def carryTwice (f : R → Data → E) (c : ℝ) (T M N : R) (X Y : Vec R)
    (F : Data) (s t : ℝ) :=
  let W := reciprocalScale c T
  let U := deformHeight T W M s
  let V := velocity T W M X
  carry f U (reciprocalScale c U) (pushScalar V N s) (pushVector V Y s)
    (pushDensity V F s) t

theorem Reads.carryTwice_deriv (p : Reads f L x) (h : Spacelike T) (c : ℝ)
    (M N : R) (X Y : Vec R) (F : Data) :
    HasDerivAt (fun s : ℝ => deriv (carryTwice f c T M N X Y F s) 0)
      (L (successive T (reciprocalScale c T) (reciprocalSlope c) M N X Y F x)) 0 :=
  p.follow_deriv h (physical_marked c T M N X Y)
    (pushDensity_zero (velocity T (reciprocalScale c T) M X) F) (density_rows _ _)

theorem Reads.exchange (p : Reads f L x) (h : Spacelike T) (c : ℝ)
    (M N : R) (X Y : Vec R) (F : Data) :
    deriv (fun s : ℝ => deriv (carryTwice f c T M N X Y F s) 0) 0 -
    deriv (fun s : ℝ => deriv (carryTwice f c T N M Y X F s) 0) 0 =
    deriv (carry f T (reciprocalScale c T) (lapseBracket M N X Y)
      (shiftBracket T (reciprocalScale c T) M N X Y) F) 0 := by
  rw [(p.carryTwice_deriv h _ _ _ _ _ _).deriv,(p.carryTwice_deriv h _ _ _ _ _ _).deriv,
    ← map_sub,hypersurface h,(p.carry_deriv h _ _ _ _).deriv]
#print axioms Reads.carryTwice_deriv
#print axioms Reads.exchange

end ADM.Slice.GraphFlux.ProperNormal

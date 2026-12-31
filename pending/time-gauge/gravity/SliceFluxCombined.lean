import SliceFluxSurface

/-! # The mixed lapse and shift algebra in a graph chart -/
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
def velocity (T W N : R) (Y : Vec R) : Vec R := v T W N + Y

/-- Keep the second lapse fixed at the marks. -/
def nextB (T W W' M N : R) (X : Vec R) : R :=
  db T W W' M N - b T W (adv X N)

/-- The second shift is a vector at the marks and is pushed forward. -/
def nextV (T W W' M N : R) (X Y : Vec R) : Vec R :=
  dv T W W' M N - v T W (adv X N) + flowBracket Y (velocity T W M X)

def lapseBracket (M N : R) (X Y : Vec R) : R := adv Y M - adv X N
def shiftBracket (T W M N : R) (X Y : Vec R) : Vec R :=
  tangential T W M N + flowBracket Y X

theorem nextB_sub (T W W' M N : R) (X Y : Vec R) :
    nextB T W W' M N X - nextB T W W' N M Y =
      b T W (lapseBracket M N X Y) := by
  rw [nextB,nextB,vertical_symm,lapseBracket,b,b,b,mul_sub]
  abel

theorem nextV_sub (h : Spacelike T) (W W' M N : R) (X Y : Vec R) :
    nextV T W W' M N X Y - nextV T W W' N M Y X +
      flowBracket (velocity T W M X) (velocity T W N Y) =
    velocity T W (lapseBracket M N X Y) (shiftBracket T W M N X Y) := by
  rw [shiftBracket,← v_bracket h W W' M N]
  simp only [nextV,velocity,lapseBracket,v_sub,flow_add_left,flow_add_right]
  rw [flow_antisym Y (v T W M)]
  abel
#print axioms nextB_sub
#print axioms nextV_sub

end ADM.Slice.GraphFlux.ProperNormal

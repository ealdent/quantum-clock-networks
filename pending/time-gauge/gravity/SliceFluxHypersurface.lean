import SliceFluxCombined

/-! # Strong hypersurface-deformation algebra of radiative curvature readings -/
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
open Tidal.Fock (Core)
open WaveSharp.Particles (H)

def changeReading (T W M : R) (X : Vec R) (F : Data) (x : Core) : H :=
  motion T (b T W M) (velocity T W M X) F x

def successive (T W W' M N : R) (X Y : Vec R) (F : Data) (x : Core) : H :=
  ordered T (b T W M) (b T W N) (nextB T W W' M N X)
    (velocity T W M X) (velocity T W N Y) (nextV T W W' M N X Y) F x

/-- Mixed strong derivatives on the common finite-particle core.
    The test is a density in the fixed background frame. -/
theorem hypersurface (h : Spacelike T) (W W' M N : R) (X Y : Vec R)
    (F : Data) (x : Core) :
    successive T W W' M N X Y F x - successive T W W' N M Y X F x =
      changeReading T W (lapseBracket M N X Y) (shiftBracket T W M N X Y) F x := by
  rw [successive,successive,ordered_sub h,nextB_sub,nextV_sub h]
  rfl

theorem normals (h : Spacelike T) (W W' M N : R) (F : Data) (x : Core) :
    successive T W W' M N 0 0 F x - successive T W W' N M 0 0 F x =
      sample T (drag (tangential T W M N) F) x := by
  have ha : lapseBracket M N 0 0 = 0 := by simp [lapseBracket,adv]
  have hb : flowBracket 0 0 = 0 := by funext i; simp [flowBracket]
  have hz : curlOp 0 = 0 := by
    simpa only [sub_self] using curl_sub 0 0
  rw [hypersurface h,changeReading,ha,shiftBracket,hb,add_zero,velocity,motion,
    tangentDensity,show v T W 0 = 0 by funext i; simp [v],zero_add,b,mul_zero,
    _root_.zero_smul,hz,add_zero]
#print axioms hypersurface
#print axioms normals

end ADM.Slice.GraphFlux.ProperNormal

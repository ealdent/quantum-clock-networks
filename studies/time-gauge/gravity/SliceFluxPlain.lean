import SliceFluxLocality

/-! # From flux tests to ordinary smooth detector weights, preserving locality -/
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
/-- The detector integrates against the marked coordinate measure. The
    graph normal matrix is absorbed into its smooth test tensor. -/
def plain (h : Spacelike T) (A : Data) : Data := solve h A

theorem plain_flux (h : Spacelike T) (A G : Data) :
    flux T (plain h A) G = avg (dot A G) := by
  rw [flux,density_gate,plain,gate_solve h]

theorem plain_read (h : Spacelike T) (A : Data) (i : Index) :
    coefficient T i (plain h A) = (2:ℝ)⁻¹ * avg (dot A (wave T i)) := by
  rw [coefficient,LinearMap.smul_apply,test_apply,smul_eq_mul,plain_flux]

theorem plain_zero {F : Data} {x : Point} (h : Spacelike T) (hz : ZeroAt F x) :
    ZeroAt (plain h F) x := by
  apply detect h
  rw [density_gate,plain,gate_solve]
  simp [dot,pair,hz.1,hz.2]

theorem plain_gate (h : Spacelike T) (F : Data) : plain h (gate T F) = F := by
  have he : gate T (plain h (gate T F) - F) = 0 := by
    rw [map_sub,plain,gate_solve,sub_self]
  have hz (x : Point) := detect h (F:=plain h (gate T F) - F) (x:=x)
    (by rw [density_gate,he]; simp [dot,pair])
  apply Prod.ext <;> funext j k <;> apply eval_ext <;> intro x
  · simpa [sub_eq_zero] using (hz x).1 j k
  · simpa [sub_eq_zero] using (hz x).2 j k

theorem gate_zero {F : Data} {x : Point} (T : R) (hz : ZeroAt F x) :
    ZeroAt (gate T F) x := by
  have he : EqAt F 0 x := by
    constructor <;> intro j k <;> simp [hz.1,hz.2]
  have hu := gate_at (T:=T) (U:=T) (EventuallyEq.refl ..) he
  rw [map_zero] at hu
  constructor <;> intro j k
  · simpa using hu.1 j k
  · simpa using hu.2 j k

#print axioms plain_flux
#print axioms plain_read
#print axioms plain_zero
#print axioms plain_gate
#print axioms gate_zero

end ADM.Slice.GraphFlux

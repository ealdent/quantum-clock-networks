import SliceFluxTerms

/-! # A common series represents the field on every admissible surface -/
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
open WaveSharp.Particles (H term j)
open Tidal.Fock (Mode code Core vector)

theorem quantumSum (h : Spacelike T) (F : Data) (x : Core) :
    HasSum (fun m => quantumTerm (creator T F) m x) (j (vector (observable h F x))) := by
  let a := Tidal.Fock.reindex (creator T F)
  have ht : HasSum (fun i => term a i (vector x)) (j (vector (observable h F x))) :=
    (WaveSharp.Particles.term_sum (Tidal.Fock.reindex_sum (creator_sum h F)) (vector x)).hasSum
  have hs := code.hasSum_iff.mpr ht
  refine (Subtype.val_injective (p:=fun k : Mode => k.1 ≠ 0) |>.hasSum_iff
    (f:=fun k => term a (code k) (vector x)) (fun k hk => ?_)).mpr hs
  have hz : k.1 = 0 := Classical.byContradiction fun hn => hk ⟨⟨k,hn⟩,rfl⟩
  simp [a,term,Tidal.Fock.reindex,creator,hz]

/-- Outside the open set of spacelike parameters this is only a total
    function used to state derivatives. -/
def action (T : R) (F : Data) (x : Core) : H :=
  ∑' m, quantumTerm (creator T F) m x

theorem action_eq (h : Spacelike T) (F : Data) (x : Core) :
    action T F x = j (vector (observable h F x)) := (quantumSum h F x).tsum_eq

#print axioms quantumSum
#print axioms action_eq

end ADM.Slice.GraphFlux

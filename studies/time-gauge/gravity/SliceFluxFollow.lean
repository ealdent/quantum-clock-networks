import SliceFluxCarry

/-! # Mixed strong derivatives for the lapse and shift on transported marks -/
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

variable {W W' M N : R} {X Y : Vec R} {U A J : ℝ → R} {Z : ℝ → Vec R}

def follow (f : R → Data → E) (U A J : ℝ → R) (Z : ℝ → Vec R)
    (B : ℝ → Data) (s : ℝ) :=
  deriv (carry f (U s) (A s) (J s) (Z s) (B s)) 0

theorem Reads.follow_deriv (p : Reads f L x) (h : Spacelike T)
    (q : MarkedTangent T W W' M N X Y U A J Z)
    {B : ℝ → Data} {F : Data} (hb : B 0 = F) (hd : Rows B (drag (velocity T W M X) F)) :
    HasDerivAt (follow f U A J Z B) (L (successive T W W' M N X Y F x)) 0 := by
  have hs : Spacelike (U 0) := by rw [q.graph]; exact h
  have hv := hd.drag_op (V:=fun s => velocity (U s) (A s) (J s) (Z s)) (q.nextV_jet h)
  simp only [hb,q.graph,q.scale,q.lapse,q.shift] at hv
  have he := p.path hs q.graphJet (hd.tangent hv q.graphJet (q.nextB_jet h) hs)
  simp only [hb,q.graph,q.scale,q.lapse,q.shift] at he
  rw [successive,ordered,readTwice_eq h]
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [jet_space hs q.graphJet] with s ht
  rw [p _ ht]
  exact (p.carry_deriv ht (A s) (J s) (Z s) (B s)).deriv
#print axioms Reads.follow_deriv

end ADM.Slice.GraphFlux.ProperNormal

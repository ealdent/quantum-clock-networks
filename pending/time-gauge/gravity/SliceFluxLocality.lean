import SliceFluxBend
import SliceFluxFlat

/-! # Causal commutation on all smooth spacelike graphs and across separated patches -/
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
variable {U V : R} {F G : Data}

theorem causal (h : Spacelike T) : Causal h := bend flat_local h

theorem graph_response (h : Spacelike T) (k : Spacelike V)
    (hs : Separates T F U G V) : flux U (response h U F) G = 0 :=
  separated_flux (causal h) k hs

theorem graph_local (h : Spacelike T) (k : Spacelike U) (v : Spacelike V)
    (hs : Separates T F U G V) :
    Commute (observable h F) (observable k G) ∧
      ∀ r t, Commute (pulse h F r) (pulse k G t) :=
  ⟨separate_commute (causal h) k v hs,separate_pulse (causal h) k v hs⟩

theorem same_graph (h : Spacelike T)
    (hs : ∀ x, ¬ ZeroAt G x → ∀ᶠ y in 𝓝 x, ZeroAt F y) :
    Commute (observable h F) (observable h G) ∧
      ∀ r t, Commute (pulse h F r) (pulse h G t) :=
  graph_local h h h ⟨fun _ => .inr (EventuallyEq.refl ..),fun x hx => ⟨rfl,hs x hx⟩⟩

#print axioms causal
#print axioms graph_response
#print axioms graph_local
#print axioms same_graph

end ADM.Slice.GraphFlux

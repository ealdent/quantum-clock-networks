import SliceFluxLocalTest

/-! # An exact geometric criterion for zero response between two graphs -/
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

/-- Locality for tests on this one slice, stated using the closed support. -/
def Causal (h : Spacelike T) : Prop :=
  ∀ (F : Data) (x : Point), (∀ᶠ y in 𝓝 x, ZeroAt F y) → ZeroAt (response h T F) x

/-- An intermediate spacelike graph agrees locally with the emitting graph
    over the closed source support, and meets the receiving graph on the
    test. The two supports are spatially disjoint there. -/
structure Separates (T : R) (F : Data) (U : R) (G : Data) (V : R) : Prop where
  source : ∀ x, (∀ᶠ y in 𝓝 x, ZeroAt F y) ∨ Same x T V
  target : ∀ x, ¬ ZeroAt G x → eval x V = eval x U ∧ ∀ᶠ y in 𝓝 x, ZeroAt F y

theorem through {h : Spacelike T} (hc : Causal h) (k : Spacelike V)
    (hs : Separates T F U G V) (x : Point) (hx : ¬ ZeroAt G x) :
    ZeroAt (response h U F) x := by
  have he : SameOn (response h T F) T V := by
    intro y hy
    exact (hs.source y).resolve_left (fun hz => hy (hc F y hz))
  obtain ⟨hxv,hxf⟩ := hs.target x hx
  have hv : ZeroAt (response h V F) x :=
    SameOn.propagate (ha := (extracted h F).twist_rapid) he k (hc F x hxf)
  exact (build_at hxv (extracted h F).twist_rapid).zero hv

theorem separated_flux {h : Spacelike T} (hc : Causal h) (k : Spacelike V)
    (hs : Separates T F U G V) : flux U (response h U F) G = 0 :=
  vanishing_flux U _ G (through hc k hs)

#print axioms through
#print axioms separated_flux

end ADM.Slice.GraphFlux

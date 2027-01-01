import SliceFluxPatch
import SliceFluxPulseMove

/-! # From horizontal locality to exact graph and pulse commutation -/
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
/-- Classical locality on the horizontal leaves transports to every
    smooth spacelike time graph. -/
theorem bend (hor : ∀ s, Causal (flat_space s)) (h : Spacelike T) : Causal h := by
  intro F x hf
  obtain ⟨V,k,hv,hs⟩ := flatten h F x hf
  have he : ∀ᶠ y in 𝓝 x, eval y (obstruction V (eval x T) F) = 0 := by
    filter_upwards [hv,hf] with y hvy hfy
    exact (obstruction_zero ..).mpr ⟨hvy,hfy⟩
  obtain ⟨b,hne,hb⟩ := local_cut (V:=obstruction V (eval x T) F) (x:=x)
    (he.mono fun _ hq => hq.trans he.self_of_nhds.symm)
  rw [he.self_of_nhds] at hb
  exact transfer_zero h k (hor (eval x T)) hs rfl hne hb

/-- Two source and target patches can have distinct clocks and tilts. -/
theorem separate_commute {U V : R} {F G : Data} {h : Spacelike T}
    (hc : Causal h) (k : Spacelike U) (v : Spacelike V) (hs : Separates T F U G V) :
    Commute (observable h F) (observable k G) := by
  apply sub_eq_zero.mp
  rw [commutator,separated_flux hc v hs]
  simp

theorem separate_pulse {U V : R} {F G : Data} {h : Spacelike T}
    (hc : Causal h) (k : Spacelike U) (v : Spacelike V) (hs : Separates T F U G V)
    (r t : ℝ) : Commute (pulse h F r) (pulse k G t) := by
  change pulse h F r * pulse k G t = _
  rw [pulse_exchange,separated_flux hc v hs]
  simp

#print axioms bend
#print axioms separate_commute
#print axioms separate_pulse

end ADM.Slice.GraphFlux

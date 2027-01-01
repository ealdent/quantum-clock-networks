import TorusDefectTransfer

/-! # Finite probability transport for every state and every positive Planck parameter -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Defect
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open AntiWick (turn character Invariant)
open AntiWick.Infinite (AllMode AllOcc neutral component physical)
open AntiWick.Infinite.Packet (Localized drift)
open AntiWick.Infinite.Packet.Charge (occupationLaw omitted outside)
open TorusUnitary (Path)
variable {s c a : ℝ} {u : Atlas s c} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open AntiWick.Infinite.Packet.Charge (ball)
open Short (Section)
variable {R L h T δ ε κ r t : ℝ} {S : Finset Site}

def Moves (ha : Window u a) (T h : ℝ) (x y : ↥neutral) : Prop :=
  ‖x‖ = 1 ∧ ∃ (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (J : Section)
    (κ r t : ℝ), |κ| * |t-r| ≤ T ∧ (evolution b ρ ha J).U (κ/h) r t x = y

variable {ha : Window u a} {x y : ↥neutral}

theorem Moves.reverse (hm : Moves ha T h x y) : Moves ha T h y x := by
  obtain ⟨hx,b,ρ,J,l,p,q,ht,rfl⟩ := hm
  exact ⟨((evolution b ρ ha J).U_norm _ _ _ _).trans hx,b,ρ,J,l,q,p,
    by rwa [abs_sub_comm],(evolution b ρ ha J).U_inverse _ _ _ _⟩

theorem Moves.transfer (hm : Moves ha T h x y) (hh : 0 < h) (hL : WeakBound u a L)
    (hR : 0 < R) (hS : ball R ⊆ S) (hd : 0 < δ) (he : 0 < ε)
    (hscale : 2*a*L*T*(2/δ)/R^3 ≤ ε)
    {j : I} {q : ℝ} (hi : Concentrated S j q (δ*ε/4) (ε^2/16) h x) :
    Concentrated S j q δ ((2*ε)^2) h y := by
  obtain ⟨hx,b,ρ,J,l,p,v,ht,rfl⟩ := hm
  let A := evolution b ρ ha J
  refine event_mass hd (ε:=2*ε) (fun θ hθ => ?_)
  have hθ' : |θ| ≤ 2/δ := by rw [abs_of_nonneg hθ.1]; exact hθ.2
  have hl := hL.1
  have hpos := ha.pos
  have hT := (mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans ht
  have hc : ‖probe S j θ h * A.U (l/h) p v - A.U (l/h) p v * probe S j θ h‖ ≤ ε := by
    refine (evolution_bound ha hL hR hS b ρ J j l θ p v hh).trans (le_trans ?_ hscale)
    rw [show 2*a*L * |l| * |θ| * |v-p| = 2*a*L*(|l| * |v-p|)*|θ| by ring]
    gcongr
  have hi' := hi.probe_error hx he (by field_simp; linarith) le_rfl hθ'
  rw [two_mul]
  exact (transport_norm (A.U_norm (l/h) p v) hx (exponential θ q)).trans_lt (add_lt_add_of_le_of_lt hc hi')

#print axioms Moves.reverse
#print axioms Moves.transfer

end ADM.Quantum.TorusAtlas.Clip.Defect

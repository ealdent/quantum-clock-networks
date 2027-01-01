import TorusGravitonEdgeDerivative
import TorusGravitonEdgeEnergy
import TorusGravitonRapid

/-! # A stable phase reading from any initial epoch -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Edge
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral End)
open Sample (Hilbert)
open Real (exp)
variable {s c a x t k q p h D C ε η : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {N L : ℕ} {i : Site} {y : Hilbert}
  {z : ℂ} {ψ : ℝ → Hilbert}

/-- A time-independent majorant for 1 ≤ K ≤ 4. No estimate on the
time derivative of the state is needed outside the finite table. -/
def transportCost (s c a : ℝ) := exp ((8*velocityBound s c a + 1)*(2*a))

theorem transport_pos (s c a : ℝ) : 0 < transportCost s c a := Real.exp_pos _

theorem phase_transport (hL : 0 < L) (hc : c ≠ 0) (hi : siteFreq i ≤ 4) (s : ℝ)
    (hqp : q ≠ 0 ∨ p ≠ 0) (hx : |x| ≤ a) (ht : |t| ≤ a)
    (hy : ∀ r, |r| ≤ a → ‖ψ r‖ = 1) (he : 0 ≤ ε)
    (hd : ∀ r, |r| ≤ a → ∀ j < L, ∃ z, HasDerivAt
      (fun u => unitEntry i (ψ u).val j (j+1)) z r ∧
      ‖z - rhs (gain s c i) r (unitEntry i (ψ r).val) j (j+1)‖ ≤ ε) :
    phaseLoss i L (gain s c i) x q p ψ t ≤ transportCost s c a *
      (phaseLoss i L (gain s c i) x q p ψ x + 1 / (L:ℝ) + L * ε) := by
  let f := phaseLoss i L (gain s c i) x q p ψ
  have hu : 0 ≤ velocityBound s c a := by unfold velocityBound; positivity
  have hi' : siteFreq i ≤ 4 * ((1:ℕ):ℝ)^5 := by simpa using hi
  have hs : ∀ r, |r| ≤ a → ∃ v,
      HasDerivAt (fun r => f r + 1 / (L:ℝ) + L * ε) v r ∧
      |v| ≤ (8 * velocityBound s c a + 1) * (f r + 1 / (L:ℝ) + L * ε) := by
    intro r hr
    obtain ⟨v,hv,hb⟩ := phaseLoss_deriv hL (gain_ne hc s i) hqp x (hy r hr) (hd r hr)
    have hf : 0 ≤ f r := loss_nonneg i L (hy r hr) (phase_norm (gain_ne hc s i) x r hqp)
    have hbr : |B (gain s c i) r| ≤ velocityBound s c a := by
      simpa using B_upper s c hi' hr
    have hn : 0 ≤ f r + 1 / (L:ℝ) := by positivity
    have hn' : 0 ≤ (L:ℝ) * ε := by positivity
    refine ⟨v,(hv.add_const _).add_const _,hb.trans ?_⟩
    change 8 * |B (gain s c i) r| * (f r + 1 / (L:ℝ)) + L * ε ≤ _
    linarith only [hn,mul_le_mul_of_nonneg_right hbr hn,mul_nonneg hu hn']
  refine le_trans ?_ (gronwall_from (f := fun r => f r + 1/(L:ℝ) + L*ε) hs hx ht)
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ 1 / (L:ℝ))).trans
    (le_add_of_nonneg_right (by positivity : 0 ≤ (L:ℝ) * ε))

#print axioms transport_pos
#print axioms phase_transport

end ADM.Quantum.Osgood.Pair.Edge

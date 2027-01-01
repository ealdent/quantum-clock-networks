import TorusGravitonEdgeCancel
import TorusGravitonEdgeFlux
import TorusGravitonEdgeFlow

/-! # Propagate a boundary phase without an occupation cutoff assumption at later times -/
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

def phaseLoss (i : Site) (L : ℕ) (k x q p : ℝ) (ψ : ℝ → Hilbert) (t : ℝ) :=
  loss (phase k x t q p) (moment L 1 (unitEntry i (ψ t).val))

/-- The only error from leaving the finite table is proportional to its
current phase error plus the slope of the taper. -/
theorem flux_error (i : Site) (k t : ℝ) (hL : 0 < L) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    let X := unitEntry i y.val
    ‖moment L 1 (rhs k t X) - velocity (A k t) (B k t) (moment L 1 X) (moment L 2 X)‖ ≤
      3 * |B k t| * (loss z (moment L 1 X) + (3/2) * (1 / (L:ℝ))) := by
  have h := absorb_diag i L hy hz
  rw [Sample.ev_eq,diag_entry,shift_entry] at h
  refine (norm_moment_rhs_one k t hL (entry_am i y) (entry_sum i _ hy)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold loss
  linarith only [h]

theorem phaseLoss_deriv (hL : 0 < L) (hk : k ≠ 0) (hqp : q ≠ 0 ∨ p ≠ 0) (x : ℝ)
    (hy : ‖ψ t‖ = 1)
    (hd : ∀ j < L, ∃ z, HasDerivAt (fun r => unitEntry i (ψ r).val j (j+1)) z t ∧
      ‖z - rhs k t (unitEntry i (ψ t).val) j (j+1)‖ ≤ ε) :
    ∃ u, HasDerivAt (phaseLoss i L k x q p ψ) u t ∧
      |u| ≤ 8 * |B k t| * (phaseLoss i L k x q p ψ t + 1 / (L:ℝ)) + L * ε := by
  let X := unitEntry i (ψ t).val
  let z := phase k x t q p
  have hz := phase_norm hk x t hqp
  have hn := loss_nonneg i L hy hz
  obtain ⟨d,hg,he⟩ := moment_residual L 1 k t ε
    (fun j m r => unitEntry i (ψ r).val j m) hd
  obtain ⟨v,hv,hv'⟩ := loss_deriv (f := fun r => phase k x r q p)
    (g := fun r => moment L 1 (unitEntry i (ψ r).val)) hz hn (moment L 2 X)
    (phase_deriv hk x t hqp) hg
  have hW := moment_centered i L hy hz
  have hD := flux_error i k t hL hy hz
  have hb := abs_nonneg (B k t)
  refine ⟨v,hv,hv'.trans ?_⟩
  refine (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hW hb))
    ((norm_sub_le_norm_sub_add_norm_sub d (moment L 1 (rhs k t X)) _).trans
      (add_le_add he hD))).trans ?_
  change 2 * |B k t| * loss z (moment L 1 X) +
      |B k t| * (3 * loss z (moment L 1 X) + 1/(L:ℝ)) +
      (L * ε + 3 * |B k t| * (loss z (moment L 1 X) + 3/2 * (1/(L:ℝ)))) ≤
    8 * |B k t| * (loss z (moment L 1 X) + 1 / (L:ℝ)) + L * ε
  linarith only [show 0 ≤ |B k t| * (1/(L:ℝ)) by positivity]

#print axioms flux_error
#print axioms phaseLoss_deriv

end ADM.Quantum.Osgood.Pair.Edge

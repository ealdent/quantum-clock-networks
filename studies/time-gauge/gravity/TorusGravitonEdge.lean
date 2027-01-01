import TorusGravitonEdgeFirst
import TorusGravitonEdgePhase
import TorusGravitonEdgeApprox

/-! # One phase error controls diagonal loss and second moments -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Edge
open scoped InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick.Infinite (End neutral Space)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 850000
variable {i j : Site} {L M n m : ℕ} {x : ↥neutral} {z : ℂ}

open Sample (ev)

theorem absorb_diag (i : Site) (L : ℕ) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) :
    1 - ev x (diag i L) ≤
      1 - (conj z * ⟪x,shift i L x⟫_ℂ).re + (1/(L:ℝ))/2 := by
  have h := (le_abs_self _).trans (Complex.abs_re_le_norm (conj z * ⟪x,shift i L x⟫_ℂ))
  rw [norm_mul,RCLike.norm_conj,hz,one_mul,shift_entry] at h
  rw [shift_entry]
  linarith only [h.trans (moment_first i L hx)]

theorem moment_square_phase (i : Site) (L : ℕ) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) :
    ‖moment L 2 (unitEntry i x.val) - ⟪x,(shift i L ^ 2) x⟫_ℂ‖ ≤
      1 - (conj z * ⟪x,shift i L x⟫_ℂ).re + 1/(L:ℝ) := by
  linarith only [moment_square_bound i L hx,absorb_diag i L hx hz]

theorem moment_centered (i : Site) (L : ℕ) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) :
    ‖moment L 2 (unitEntry i x.val) - 2*z*moment L 1 (unitEntry i x.val) + z^2‖ ≤
      3 * (1 - (conj z * moment L 1 (unitEntry i x.val)).re) + 1/(L:ℝ) := by
  rw [← shift_entry]
  let b := ⟪x,(shift i L ^ 2) x⟫_ℂ
  rw [show moment L 2 (unitEntry i x.val) - 2*z*⟪x,shift i L x⟫_ℂ + z^2 =
      (moment L 2 (unitEntry i x.val) - b) + (b - 2*z*⟪x,shift i L x⟫_ℂ + z^2) from by ring]
  refine (norm_add_le _ _).trans ?_
  exact (add_le_add (moment_square_phase i L hx hz) (phase_square i L hx hz)).trans_eq (by ring)

#print axioms shift_norm
#print axioms diag_ev
#print axioms entry_sum
#print axioms entry_am
#print axioms moment_loss
#print axioms shift_commute_adjoint
#print axioms phase_square
#print axioms moment_square
#print axioms absorb_diag
#print axioms moment_square_phase
#print axioms moment_centered

end ADM.Quantum.Osgood.Pair.Edge

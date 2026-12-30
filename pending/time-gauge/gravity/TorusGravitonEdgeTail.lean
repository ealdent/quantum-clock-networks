import TorusGravitonEdgeSquare

/-! # Uniform occupation control of the weighted off-diagonals -/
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

theorem weighted_tail (i : Site) (L d : ℕ) (hx : ‖x‖ = 1) :
    ∑ n ∈ Finset.range L, (1-taper L (n+d)) * (unitEntry i x.val (n+d) (n+d)).re ≤
      1 - ev x (diag i L) := by
  have h := weighted_loss i L d hx
  rw [Nat.add_comm L d,Finset.sum_range_add] at h
  refine le_trans ?_ h
  refine (le_of_eq ?_).trans (le_add_of_nonneg_left (Finset.sum_nonneg fun n _ =>
    mul_nonneg (sub_nonneg.mpr (taper_le _ _)) (entry_nonneg i x n)))
  exact Finset.sum_congr rfl fun n _ => by rw [Nat.add_comm n d]

theorem weighted_head (i : Site) (L : ℕ) (hx : ‖x‖ = 1) :
    ∑ n ∈ Finset.range L, (1-taper L (n+1)) * (unitEntry i x.val n n).re ≤
      1 - ev x (diag i L) + 1/(L:ℝ) := by
  have h := weighted_loss i L 0 hx
  have hmass := mul_le_mul_of_nonneg_left (entry_sum i L hx)
    (by positivity : (0:ℝ) ≤ 1 / (L:ℝ))
  rw [mul_one,Finset.mul_sum] at hmass
  have hsum := add_le_add h hmass
  rw [Nat.add_zero,← Finset.sum_add_distrib] at hsum
  refine le_trans (Finset.sum_le_sum fun n _ => ?_) hsum
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [taper_step L n]) (entry_nonneg i x n)

/-- A single positive bound for the flux of every nonzero upper diagonal. -/
theorem weighted_entries (i : Site) (L : ℕ) {d : ℕ} (hd : 1 ≤ d) (hx : ‖x‖ = 1) :
    ∑ n ∈ Finset.range L, (1-taper L (n+1)) * ‖unitEntry i x.val n (n+d)‖ ≤
      1 - ev x (diag i L) + (1/(L:ℝ))/2 := by
  have hsum := add_le_add (weighted_head i L hx) (weighted_tail i L d hx)
  rw [← Finset.sum_add_distrib] at hsum
  have hb := (div_le_iff₀ (show (0:ℝ) < 2 by norm_num)).mpr
    (show _ ≤ (1 - ev x (diag i L) + (1/(L:ℝ))/2) * 2 from hsum.trans_eq (by ring))
  rw [Finset.sum_div] at hb
  refine (Finset.sum_le_sum fun n _ => ?_).trans hb
  rw [le_div_iff₀ (show (0:ℝ) < 2 by norm_num)]
  rw [mul_assoc]
  have he := (le_div_iff₀ (show (0:ℝ) < 2 by norm_num)).mp (entry_am i x n (n+d))
  refine (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr (taper_le _ _))).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (taper_anti L (Nat.add_le_add_left hd n)) _) (entry_nonneg _ _ _))

theorem weighted_entries_step (i : Site) {L d : ℕ} (hL : 0 < L) (hd : 1 ≤ d) (hx : ‖x‖ = 1) :
    ∑ n ∈ Finset.range L, (((n:ℝ)+1)/L) * ‖unitEntry i x.val n (n+d)‖ ≤
      1 - ev x (diag i L) + (1/(L:ℝ))/2 := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun n hn => ?_)) (weighted_entries i L hd hx)
  rw [taper_diff hL (Finset.mem_range.mp hn),Nat.cast_succ]

#print axioms weighted_tail
#print axioms weighted_head
#print axioms weighted_entries
#print axioms weighted_entries_step

end ADM.Quantum.Osgood.Pair.Edge

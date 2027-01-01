import TorusGravitonEdgeTable

/-! # A truncated linear taper measures the missing mass -/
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

theorem taper_nn (L n : ℕ) : 0 ≤ taper L n := by unfold taper; positivity

theorem taper_high (h : L ≤ n) : taper L n = 0 := by
  rw [taper,Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div]

theorem taper_le (L n : ℕ) : taper L n ≤ 1 := by
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.sub_le _ _)) (Nat.cast_nonneg _)

theorem taper_anti (L : ℕ) (h : n ≤ m) : taper L m ≤ taper L n := by
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_left h L)) (Nat.cast_nonneg _)

theorem taper_diff (hL : 0 < L) (hn : n ≤ L) :
    1 - taper L n = (n:ℝ) / L := by
  rw [taper,Nat.cast_sub hn,sub_div,div_self (by positivity)]
  ring

theorem taper_step (L n : ℕ) : taper L n ≤ taper L (n+1) + 1 / (L:ℝ) := by
  rw [taper,taper,← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (show L-n ≤ L-(n+1)+1 by omega)

theorem diag_ev (i : Site) (L : ℕ) (x : ↥neutral) :
    0 ≤ ev x (diag i L) ∧ ev x (diag i L) ≤ ‖x‖^2 := by
  rw [diag_sum]
  refine ⟨Finset.sum_nonneg fun n _ => mul_nonneg (taper_nn _ _) (entry_nonneg i x n),
    (Finset.sum_le_sum ?_).trans (entry_mass i L x)⟩
  exact fun n _ => mul_le_of_le_one_left (entry_nonneg i x n) (taper_le L n)

theorem diag_extend (i : Site) (L M : ℕ) (x : ↥neutral) :
    ∑ n ∈ Finset.range (L+M), taper L n * (unitEntry i x.val n n).re = ev x (diag i L) := by
  rw [diag_sum,Finset.sum_range_add]
  simp only [taper_high (Nat.le_add_right L _),zero_mul,Finset.sum_const_zero,add_zero]

theorem weighted_loss (i : Site) (L M : ℕ) (hx : ‖x‖ = 1) :
    ∑ n ∈ Finset.range (L+M), (1 - taper L n) * (unitEntry i x.val n n).re ≤
      1 - ev x (diag i L) := by
  simp only [sub_mul,one_mul,Finset.sum_sub_distrib,diag_extend i L M]
  exact sub_le_sub (entry_sum i (L+M) hx) le_rfl

theorem moment_loss (i : Site) (L : ℕ) (hx : ‖x‖ = 1) :
    ∑ n ∈ Finset.range (L+1), (n:ℝ) / L * (unitEntry i x.val n n).re ≤
      1 - ev x (diag i L) := by
  by_cases hL : 0 < L
  · refine le_trans (Finset.sum_le_sum fun n hn => ?_) (weighted_loss i L 1 hx)
    rw [taper_diff hL (Nat.le_of_lt_succ (Finset.mem_range.mp hn))]
  have h := (diag_ev i L x).2
  rw [hx,one_pow] at h
  rw [Nat.eq_zero_of_not_pos hL]
  simp only [Nat.cast_zero,div_zero,zero_mul,Finset.sum_const_zero]
  exact sub_nonneg.mpr (by rwa [Nat.eq_zero_of_not_pos hL] at h)

#print axioms taper_nn
#print axioms taper_le
#print axioms taper_anti
#print axioms taper_diff
#print axioms taper_step
#print axioms diag_ev
#print axioms weighted_loss
#print axioms moment_loss

end ADM.Quantum.Osgood.Pair.Edge

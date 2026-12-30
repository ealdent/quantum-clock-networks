import TorusGravitonEdgeWeights

/-! # The first moment controls the tapered diagonal mass -/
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

theorem weighted_diag_step (i : Site) (L : ℕ) (hx : ‖x‖ = 1) :
    ∑ n ∈ Finset.range L, taper L n * (unitEntry i x.val (n+1) (n+1)).re ≤
      ev x (diag i L) + 1/(L:ℝ) := by
  have aux (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
      ∑ n ∈ Finset.range L, f (n+1) ≤ ∑ n ∈ Finset.range (L+1), f n := by
    rw [Finset.sum_range_succ']
    exact le_add_of_nonneg_right (hf 0)
  have h₁ := (aux (fun n => taper L n * (unitEntry i x.val n n).re)
    (fun n => mul_nonneg (taper_nn _ _) (entry_nonneg _ _ _))).trans_eq
    (diag_extend i L 1 x)
  have h₂ := mul_le_mul_of_nonneg_left ((aux (fun n => (unitEntry i x.val n n).re)
    (entry_nonneg i x)).trans (entry_sum i (L+1) hx)) (by positivity : (0:ℝ) ≤ 1/(L:ℝ))
  rw [mul_one,Finset.mul_sum] at h₂
  have ht := add_le_add h₁ h₂
  rw [← Finset.sum_add_distrib] at ht
  refine (Finset.sum_le_sum fun n _ => ?_).trans ht
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (taper_step L n) (entry_nonneg _ _ _)

theorem moment_first (i : Site) (L : ℕ) (hx : ‖x‖ = 1) :
    ‖moment L 1 (unitEntry i x.val)‖ ≤ ev x (diag i L) + (1/(L:ℝ))/2 := by
  rw [moment]
  have ht := add_le_add (diag_sum i L x).symm.le (weighted_diag_step i L hx)
  rw [← Finset.sum_add_distrib] at ht
  have hb := (div_le_iff₀ (show (0:ℝ) < 2 by norm_num)).mpr
    (show _ ≤ (ev x (diag i L) + (1/(L:ℝ))/2) * 2 from ht.trans_eq (by ring))
  rw [Finset.sum_div] at hb
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => ?_).trans hb)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (taper_nn _ _),
    ← mul_add,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (entry_am i x n (n+1)) (taper_nn _ _)

#print axioms weighted_diag_step
#print axioms moment_first

end ADM.Quantum.Osgood.Pair.Edge

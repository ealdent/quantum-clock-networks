import LatticeGaugeCoercive
import LatticeShearBase

/-! # Uniform size of the perturbed normal metric velocity -/
noncomputable section
namespace ADM.Quantum.LatticeGauge
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced LatticeChart
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 800000


/-- Velocity from the shifted momentum at the flat metric. -/
def residual (P : Tensor R) : Tensor R := fun i j =>
  2 * P i j - diag P * delta i j

variable {A : Tensor R} {M : ℝ}

theorem diag_bound (h : ∀ x i j, |eval x (A i j)| ≤ M) (x : Point) :
    |eval x (diag A)| ≤ 3*M := by
  simp only [diag,map_add,Fin.sum_univ_three]
  have h₁ := abs_add_le (eval x (A 0 0)) (eval x (A 1 1))
  have h₂ := abs_add_le (eval x (A 0 0)+eval x (A 1 1)) (eval x (A 2 2))
  linarith [h x 0 0,h x 1 1,h x 2 2]

theorem entry_bound (hM : 0 < M) (h : ∀ x i j, |eval x (A i j)| ≤ M)
    (t : ℝ) (x : Point) (i j : I) :
    |eval x (residual (t • A) i j)| ≤ |t| * (5*M) := by
  have he : diag (t • A) = t • diag A := by simp [diag,Finset.smul_sum]
  rw [residual,Pi.smul_apply,Pi.smul_apply,he,map_sub,map_mul,map_ofNat,map_smul,
    map_mul,map_smul,smul_eq_mul,smul_eq_mul]
  have hd : |eval x (delta i j)| ≤ 1 := by unfold delta; split <;> simp
  refine le_trans (abs_sub _ _) ?_
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  calc
    _ ≤ 2 * (|t| * M) + |t| * (3*M) * 1 := by
      gcongr
      · exact h ..
      · exact diag_bound h x
    _ = _ := by ring

theorem pair_bound (hM : 0 < M) (h : ∀ x i j, |eval x (A i j)| ≤ M)
    (t : ℝ) (x : Point) :
    eval x (pair (residual (t • A)) (residual (t • A))) ≤ 225 * M^2 * t^2 := by
  simp only [pair,map_sum,map_mul]
  calc
    _ ≤ ∑ _ : I, ∑ _ : I, (|t| * (5*M))^2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [← sq,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (entry_bound hM h t x i j) _
    _ = _ := by simp only [Fin.sum_univ_three,mul_pow,sq_abs]; ring

#print axioms entry_bound
#print axioms pair_bound

end ADM.Quantum.LatticeGauge

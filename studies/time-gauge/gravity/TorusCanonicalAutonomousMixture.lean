import TorusCanonicalAutonomousOutcomes
/-! # Unconditioned accuracy under coherent phase uncertainty -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 750000

variable {φ τ : Type} [Fintype φ] [Fintype τ] {z : φ → ℂ} {k : ℕ} {ε : ℝ}

theorem average_bound (hz : ∑ i, ‖z i‖^2 = 1) {p : φ → ℝ}
    (hp : ∀ i, p i ≤ ε) : ∑ i, ‖z i‖^2 * p i ≤ ε := by
  calc
    _ ≤ ∑ i, ‖z i‖^2 * ε := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hp i) (sq_nonneg _)
    _ = _ := by rw [←Finset.sum_mul,hz,one_mul]

theorem mix_limit (hz : ∑ i, ‖z i‖^2 = 1) (p q : φ → τ → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (ht : ∀ i, ∑ j, p i j = 1)
    (he : ∀ i, ∑ j, |p i j - q i j| ≤ ε) :
    ∑ j, |success (Step k) (extra k) * ∑ i, ‖z i‖^2 * p i j -
      ∑ i, ‖z i‖^2 * q i j| ≤ busy (Step k) (extra k) + ε := by
  let a := success (Step k) (extra k)
  let b := busy (Step k) (extra k)
  have hab : a + b = 1 := (add_comm ..).trans (weights ..)
  have hb : 0 ≤ b := busy_nonneg ..
  have point (i : φ) (j : τ) : |a * p i j - q i j| ≤ b * p i j + |p i j - q i j| := by
    refine (abs_sub_le _ (p i j) _).trans (add_le_add_right ?_ _)
    have hi : a * p i j - p i j = -(b * p i j) := by
      linarith [congrArg (· * p i j) hab]
    rw [hi,abs_neg,abs_of_nonneg (mul_nonneg hb (hp i j))]
  have aux (i : φ) : ∑ j, |a * p i j - q i j| ≤ b + ε := by
    refine (Finset.sum_le_sum (fun j _ => point i j)).trans ?_
    rw [Finset.sum_add_distrib,←Finset.mul_sum,ht,mul_one]
    exact add_le_add_left (he i) _
  calc
    _ ≤ ∑ j, ∑ i, ‖z i‖^2 * |a * p i j - q i j| := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      change |a * (‖z i‖^2*p i j) - ‖z i‖^2*q i j| ≤ _
      rw [show a * (‖z i‖^2*p i j) - ‖z i‖^2*q i j = ‖z i‖^2*(a*p i j - q i j) by ring,
        abs_mul,abs_of_nonneg (sq_nonneg _)]
    _ ≤ _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      exact average_bound hz aux

#print axioms average_bound
#print axioms mix_limit

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous

import TorusCanonicalAutonomousDistribution
/-! # Exponential probability of reaching a complete record -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 750000

variable {d h : ℕ} {u : Face d → ℂ} {p : ℝ}

def finished (h : ℕ) (u : Face d → ℂ) := ∑ S, if h ≤ S.card then ‖u S‖^2 else 0
def working (h : ℕ) (u : Face d → ℂ) := ∑ S, if h ≤ S.card then 0 else ‖u S‖^2

theorem Binomial.generating (H : Binomial u p) (z : ℝ) :
    ∑ S, z^S.card * ‖u S‖^2 = (z*p+(1-p))^d := by
  have hw := Fintype.sum_pow_mul_eq_add_pow (Fin d) (z*p) (1-p)
  simp only [Fintype.card_fin,mul_pow,mul_assoc] at hw
  simp only [H _]
  exact hw

theorem Binomial.unit (H : Binomial u p) : ∑ S, ‖u S‖^2 = 1 := by
  have hh := H.generating 1
  simpa only [one_pow,one_mul,show p+(1-p)=1 by ring] using hh

theorem Binomial.weights (H : Binomial u p) (h : ℕ) :
    working h u + finished h u = 1 := by
  rw [working,finished,← Finset.sum_add_distrib,← H.unit]
  exact Finset.sum_congr rfl fun S _ => by split <;> simp

theorem finished_unit (H : Binomial u p) (h : ℕ) : finished h u ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg fun S _ => by split <;> positivity
  · have hh : 0 ≤ working h u := Finset.sum_nonneg fun S _ => by split <;> positivity
    linarith [H.weights h]

theorem working_bound {u : Face (3*h) → ℂ} (H : Binomial u p) (hp : p ∈ Set.Icc (1/2:ℝ) 1) :
    working h u ≤ (27/32:ℝ)^h := by
  calc
    _ ≤ (2:ℝ)^h * ∑ S, (1/2:ℝ)^S.card * ‖u S‖^2 := by
      unfold working
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun S _ => ?_
      split
      · positivity
      next hs =>
        have hs' := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le_of_not_ge hs)
        rw [←mul_assoc,one_div,inv_pow,← div_eq_mul_inv]
        exact le_mul_of_one_le_left (sq_nonneg _) ((one_le_div (by positivity)).mpr hs')
    _ ≤ (2:ℝ)^h * (3/4:ℝ)^(3*h) := by
      rw [H.generating]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [hp.2]) (by linarith [hp.1]) _) (by positivity)
    _ = _ := by rw [pow_mul,←mul_pow]; norm_num

#print axioms Binomial.generating
#print axioms Binomial.unit
#print axioms Binomial.weights
#print axioms finished_unit
#print axioms working_bound

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous

import Formal.ClockReservoirIndependence

/-!
Compute the exact reference variance. The dependence on
energy origin is visible as a simple sum of squares.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable {I : Type} [Fintype I] [DecidableEq I] (n : ℕ) [NeZero n]

open Monitor Witness
variable (E : I → ℝ) (c : ℝ)
def sizeSq := ∑ i, (E i-c)^2
omit [NeZero n] in
theorem expect_sum {K : Type} [Fintype K] (a : K → ℝ) (f : K → Rack I n → ℝ) :
    expect n (fun x => ∑ i, a i * f i x) = ∑ i, a i * expect n (f i) := by
  simp only [expect,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

theorem zero_mean : (bank n E c).center = 0 := by
  have a := expect_sum n (fun i => E i-c) (fun i x => position n (x i))
  change expect n (fuel n E c) = _ at a
  change mean (paint (fuel n E c)) (reference n I) = _
  rw [paint_mean]
  simp only [average n _ (position n),centered,mul_zero,sum_const_zero] at a
  exact (sum_congr rfl fun _ _ => mul_comm ..).trans a

theorem second_total :
    expect n (fun x => fuel n E c x ^ 2) = spread n * sizeSq E c := by
  have w (x : Rack I n) : fuel n E c x ^ 2 = ∑ i, (E i-c) *
      ∑ j, (E j-c) * (position n (x i) * position n (x j)) := by
    rw [sq,fuel,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp only [w,expect_sum,covariance,mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true]
  rw [sizeSq,mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem variance : (bank n E c).variance = spread n * sizeSq E c := by
  rw [Reference.variance,zero_mean,Witness.error,Witness.miss,Complex.ofReal_zero,
    zero_smul,sub_zero,← second_total]
  change weight (paint (fuel n E c) (reference n I)) = _
  rw [weight,expect]
  exact sum_congr rfl fun i _ => by rw [paint_at,map_mul,Complex.normSq_ofReal,sq,mul_comm]

end ClockNetwork.Reservoir

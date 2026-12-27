import Formal.ClockLampFilterSignal

/-!
A diagonal upper bound on a real-to-complex linear
filter. The two row sums of a real symmetric matrix
control every direction of the output plane.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFilter
open Readout Resonance Register Offset Apparatus Grouped

variable {I : Type} [Fintype I] {u v d : I → ℝ} {x y : ℝ}

def dot (d u v : I → ℝ) := ∑ i, u i * v i / d i

structure Certificate (d u v : I → ℝ) : Prop where
  pos : ∀ i, 0 < d i
  xx : dot d u u + |dot d u v| ≤ 1
  yy : dot d v v + |dot d u v| ≤ 1

theorem cross (x y c : ℝ) : 2*x*y*c ≤ |c| * x^2 + |c| * y^2 := by
  rcases le_total 0 c with h | h
  · rw [abs_of_nonneg h]
    linarith only [mul_nonneg h (sq_nonneg (x-y))]
  rw [abs_of_nonpos h]
  linarith only [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (x+y))]

theorem form (d u v : I → ℝ) (x y : ℝ) :
    ∑ i, (x*u i+y*v i)^2 / d i =
      dot d u u * x^2 + dot d v v * y^2 + 2*x*y*dot d u v := by
  simp only [dot,sum_mul,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem dual (w : Certificate d u v) (x y : ℝ) :
    ∑ i, (x*u i+y*v i)^2 / d i ≤ x^2+y^2 := by
  rw [form]
  linarith only [mul_le_mul_of_nonneg_right w.xx (sq_nonneg x),
    mul_le_mul_of_nonneg_right w.yy (sq_nonneg y),cross x y (dot d u v)]

theorem young {d : ℝ} (w : 0 < d) (x y : ℝ) :
    2*x*y ≤ x^2/d + d*y^2 := by
  field_simp
  linarith only [sq_nonneg (x-d*y)]

end ClockNetwork.LampFilter

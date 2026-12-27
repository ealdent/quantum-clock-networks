import Formal.ClockTwinProjection

/-!
A product source with a narrow total energy cannot make the second
clock respond to a phase chosen from the first clock's reading.
All estimates retain unnormalized rows and perpendicular modes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Readout

variable {X : Type} [Fintype X]

open scoped ComplexConjugate
variable (M : Modes X) (u v : X → ℂ)

theorem response_sq (z : ℂ) (h : Complex.normSq z = 1) :
    response M u z ^ 2 ≤ 4 * Complex.normSq (dot M.g u) * Complex.normSq (dot M.h u) := by
  let c := conj z * (dot M.g u * conj (dot M.h u))
  have k : c.re ^ 2 ≤ Complex.normSq (dot M.g u) * Complex.normSq (dot M.h u) := by
    calc
      _ ≤ Complex.normSq c := by rw [Complex.normSq_apply]; nlinarith [sq_nonneg c.im]
      _ = _ := by
        unfold c
        rw [Complex.normSq_mul,Complex.normSq_mul,
                        Complex.normSq_conj,Complex.normSq_conj,h,one_mul]
  change (2*c.re)^2 ≤ _
  linarith

theorem scaled_dot (c : ℂ) : dot u (fun x => c * v x) = c * dot u v := by
  simp only [dot,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem scaled_weight (c : ℂ) :
    weight (fun x => c*v x) = Complex.normSq c * weight v := by
  simp only [weight,Complex.normSq_mul,mul_sum]

theorem row_bound (z c : ℂ) (d : ℝ) (h : Complex.normSq z = 1)
    (eq : dot M.g u * dot M.h v - dot M.h u * dot M.g v =
      d * c * dot M.g u * dot M.h u) :
    (d * response M (fun x => c*u x) z)^2 ≤ 4 * weight (fun x => c*u x) * weight v := by
  have k := determinant M u v
  rw [eq] at k
  simp only [Complex.normSq_mul,Complex.normSq_ofReal] at k
  have a := mul_le_mul_of_nonneg_left (response_sq M (fun x => c*u x) z h) (sq_nonneg d)
  rw [mul_pow,scaled_weight]
  refine a.trans ?_
  simp only [scaled_dot,Complex.normSq_mul]
  linarith only [mul_le_mul_of_nonneg_left k (Complex.normSq_nonneg c)]

theorem linear_bound {m r s : ℝ} (hm : 0 ≤ m) (hr : 0 ≤ r)
    (h : s^2 ≤ 4*m*r) (t : ℝ) : t*s ≤ r + t^2*m := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  linarith only [sq_nonneg (r-t^2*m),mul_le_mul_of_nonneg_left h (sq_nonneg t)]

end ClockNetwork.Resonance

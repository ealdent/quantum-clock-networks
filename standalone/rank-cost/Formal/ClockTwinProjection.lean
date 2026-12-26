import Formal.ClockTwinTime

/-!
Projection on two orthogonal clock modes. The difference between two
detection probabilities reads their coherence. A third answer keeps
the part outside their span.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Readout

variable {X : Type} [Fintype X]

open scoped ComplexConjugate
structure Modes (X : Type) [Fintype X] where
  g : X → ℂ
  h : X → ℂ
  low : weight g = 1
  high : weight h = 1
  distinct : dot g h = 0

theorem dual (g h : X → ℂ) : conj (dot g h) = dot h g := by
  rw [dot,dot,map_sum]
  simp only [map_mul,starRingEnd_self_apply]
  exact sum_congr rfl fun _ _ => mul_comm ..

theorem weight_nn (u : X → ℂ) : 0 ≤ weight u := sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem product_bound (a b c d : ℂ) : Complex.normSq (a*d-b*c) ≤
    (Complex.normSq a+Complex.normSq b) * (Complex.normSq c+Complex.normSq d) := by
  have k : Complex.normSq (a*d-b*c) + Complex.normSq (conj a*c+conj b*d) =
      (Complex.normSq a+Complex.normSq b) * (Complex.normSq c+Complex.normSq d) := by
    simp only [Complex.normSq_apply,Complex.mul_im,Complex.mul_re,Complex.add_im,
      Complex.add_re,Complex.sub_im,Complex.sub_re,Complex.conj_im,Complex.conj_re]
    ring
  exact le_trans (le_add_of_nonneg_right (Complex.normSq_nonneg _)) k.le

theorem linear_dot (g h v : X → ℂ) (a b : ℂ) :
    dot v (fun x => a*g x+b*h x) = a*dot v g + b*dot v h := by
  simp only [dot,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

variable (M : Modes X) (u : X → ℂ)

theorem disjoint : dot M.h M.g = 0 := by rw [← dual,M.distinct,map_zero]

theorem bessel : Complex.normSq (dot M.g u)+Complex.normSq (dot M.h u) ≤ weight u := by
  let a := dot M.g u
  let v : X → ℂ := fun x => u x-a*M.g x
  have k : dot M.h v = dot M.h u := by
    have d := linear_dot u M.g M.h 1 (-a)
    simp only [disjoint,mul_zero,add_zero,one_mul,neg_mul,← sub_eq_add_neg] at d
    exact d
  have z := cauchy M.h v
  rw [k,M.high,one_mul] at z
  have p : conj a*dot M.g u = (Complex.normSq a:ℂ) := by
    change conj a*a = _
    rw [mul_comm,Complex.mul_conj]
  unfold v at z
  rw [Readout.difference,p,Complex.ofReal_re,M.low,mul_one] at z
  unfold a at z
  linarith

theorem determinant (v : X → ℂ) :
    Complex.normSq (dot M.g u * dot M.h v - dot M.h u * dot M.g v) ≤ weight u * weight v :=
  (product_bound ..).trans (mul_le_mul (bessel ..) (bessel ..)
    (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (weight_nn _))

def prob (z : ℂ) := Complex.normSq (dot M.g u + z * dot M.h u) / 2
def response (z : ℂ) := 2 * (conj z * (dot M.g u * conj (dot M.h u))).re

theorem reads (z : ℂ) : prob M u z - prob M u (-z) = response M u z := by
  rw [prob,prob,neg_mul,← sub_eq_add_neg,Complex.normSq_add,Complex.normSq_sub,
    response,mul_left_comm (conj _),map_mul (starRingEnd ℂ)]
  ring

theorem keeps (z : ℂ) (h : Complex.normSq z = 1) : prob M u z + prob M u (-z) ≤ weight u := by
  rw [prob,prob,neg_mul,← sub_eq_add_neg,Complex.normSq_add,Complex.normSq_sub,
    Complex.normSq_mul,h]
  linarith [bessel M u]

end ClockNetwork.Resonance

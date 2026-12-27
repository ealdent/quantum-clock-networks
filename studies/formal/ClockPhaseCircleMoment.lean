import Formal.ClockPhaseCircleKernel

/-!
The mean kernel against a finite distribution dominates its constant term as soon as the relevant cosine moments are nonnegative.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseCircle
open Readout Resonance Register Offset Apparatus Grouped

open Real
open BandClock (node tick)
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J]
variable {w a : I → ℝ} {z : ℝ} {m n k : ℕ} {x u t : ℝ}
variable {v b : J → ℝ}


def moment (w a : I → ℝ) (k : ℕ) :=
  ∑ i, w i * cos ((k:ℝ)*(2*a i))

def average (w a : I → ℝ) (n : ℕ) :=
  ∑ i, w i * kernel (cos (2*a i)) n

theorem first (w a : I → ℝ) : average w a 0 = 0 := by
  simp [average,kernel]

theorem step (w a : I → ℝ) (n : ℕ) :
    average w a (n+1) - average w a n =
      ∑ i, w i + 2 * ∑ j ∈ range n, moment w a (j+1) := by
  simp only [average,← sum_sub_distrib,← mul_sub,increments,mul_add,mul_one,
    sum_add_distrib,moment,Nat.cast_add,Nat.cast_one,mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

theorem lower (g : ∀ k, 0 < k → k < m → 0 ≤ moment w a k) (h : n ≤ m) :
    (n:ℝ)*(∑ i, w i) ≤ average w a n := by
  induction n with
  | zero => simp [first]
  | succ n ih =>
    have e : 0 ≤ ∑ j ∈ range n, moment w a (j+1) :=
      sum_nonneg fun j hj => g _ (Nat.succ_pos _) (by have := mem_range.mp hj; omega)
    rw [Nat.cast_succ]
    linarith only [ih (by omega),step w a n,e]

theorem exact_mean (g : ∀ k, 0 < k → k < m → moment w a k = 0) (h : n ≤ m) :
    average w a n = (n:ℝ)*(∑ i, w i) := by
  induction n with
  | zero => simp [first]
  | succ n ih =>
    have e : ∑ j ∈ range n, moment w a (j+1) = 0 :=
      sum_eq_zero fun j hj => g _ (Nat.succ_pos _) (by have := mem_range.mp hj; omega)
    rw [Nat.cast_succ]
    linarith only [ih (by omega),step w a n,e]

end ClockNetwork.PhaseCircle

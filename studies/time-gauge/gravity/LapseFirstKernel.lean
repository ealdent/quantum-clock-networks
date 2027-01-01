import LapseFirstSum

/-! # A finite square identity for adjacent phase differences -/
noncomputable section
namespace ADM.LapseShell.First
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Torus TorusSpace Phase Quantum Dual MeasureTheory Finset
open scoped Real
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

def square (c s : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ range N, c n)^2 + (∑ n ∈ range N, s n)^2

variable {c s b : ℕ → ℝ}

/-- Shift invariance suffices. The phases need no global real lifts. -/
theorem diag_sum (hc : c 0 = 1) (hs : s 0 = 0)
    (hd : ∀ i j, c (i+1)*c (j+1)+s (i+1)*s (j+1) = c i*c j + s i*s j)
    (N : ℕ) :
    c N * (∑ n ∈ range N, c n) + s N * (∑ n ∈ range N, s n) =
      ∑ n ∈ range N, c (n+1) := by
  simp only [mul_sum,← sum_add_distrib]
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ',sum_range_succ]
    simp only [hd,ih,hc,hs,mul_one,mul_zero,add_zero]

theorem pair_line (h : ∀ n, b n + b (n+1) = 2 * b 0 * c (n+1)) (N : ℕ) :
    (∑ n ∈ range N, b n) + (∑ n ∈ range (N+1), b n) =
      b 0 * (1 + 2*(∑ n ∈ range N, c (n+1))) := by
  rw [sum_range_succ',← add_assoc,← sum_add_distrib]
  simp only [h,← mul_sum]
  ring

theorem pair_square (hc : c 0 = 1) (hs : s 0 = 0)
    (hd : ∀ i j, c (i+1)*c (j+1)+s (i+1)*s (j+1) = c i*c j + s i*s j)
    (hu : ∀ n, c n*c n+s n*s n = 1)
    (h : ∀ n, b n + b (n+1) = 2 * b 0 * c (n+1)) (N : ℕ) :
    pairSum b N = b 0 * square c s N := by
  induction N with
  | zero => simp [pairSum,square]
  | succ n ih =>
    rw [pair_succ,ih,pair_line h,← diag_sum hc hs hd n]
    simp only [square, sum_range_succ]
    linear_combination -(b 0) * hu n

#print axioms diag_sum
#print axioms pair_line
#print axioms pair_square

end ADM.LapseShell.First

import Formal.ClockBandClockModes

/-!
A finite Fejér kernel in the cosine variable, defined by its three-term recurrence. The same polynomial at a real point above one is the comparison coefficient.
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


def kernel (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n+2 => 2 + 2*x*kernel x (n+1) - kernel x n

theorem peak (n : ℕ) : kernel 1 n = (n:ℝ)^2 := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [kernel]
  | one => norm_num [kernel]
  | more n ih₀ ih₁ =>
    rw [kernel,ih₀,ih₁]
    push_cast
    ring

theorem up (g : 1 ≤ u) (n : ℕ) :
    0 ≤ kernel u n ∧ kernel u n < kernel u (n+1) := by
  induction n with
  | zero => norm_num [kernel]
  | succ n ih =>
    have p := ih.1.trans ih.2.le
    refine ⟨p,?_⟩
    rw [kernel]
    nlinarith only [g,p,ih.2]

theorem positive (g : 1 ≤ u) (p : 0 < m) : 0 < kernel u m := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  exact lt_of_le_of_lt (up g n).1 (up g n).2

theorem identity (t : ℝ) (n : ℕ) :
    (1-cos t)*kernel (cos t) n = 1-cos (n*t) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [kernel]
  | one => norm_num [kernel]
  | more n ih₀ ih₁ =>
    have e : cos (((n:ℝ)+2)*t) + cos ((n:ℝ)*t) = 2*cos ((n+1:ℝ)*t)*cos t := by
      rw [show ((n:ℝ)+2)*t = (n+1:ℝ)*t+t by ring,
        show (n:ℝ)*t = (n+1:ℝ)*t-t by ring,cos_add,cos_sub]
      ring
    rw [kernel]
    push_cast at ih₁ ⊢
    linear_combination 2*cos t*ih₁ - ih₀ + e

theorem nonnegative (t : ℝ) (n : ℕ) : 0 ≤ kernel (cos t) n := by
  rcases (cos_le_one t).eq_or_lt with h|h
  · rw [h,peak];exact sq_nonneg _
  exact nonneg_of_mul_nonneg_right ((identity t n).symm.trans_ge
    (sub_nonneg.mpr (cos_le_one _))) (sub_pos.mpr h)

theorem increments (t : ℝ) (n : ℕ) :
    kernel (cos t) (n+1) - kernel (cos t) n =
      1 + 2 * ∑ j ∈ range n, cos (((j:ℝ)+1)*t) := by
  induction n with
  | zero => norm_num [kernel]
  | succ n ih =>
    have e := identity t (n+1)
    rw [kernel,sum_range_succ]
    push_cast at e
    linear_combination ih - 2*e

end ClockNetwork.PhaseCircle

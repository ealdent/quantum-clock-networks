import Formal.ClockBentMaximumLimit

/-!
Above the interval of cosine values, a short distance from one keeps the Fejér polynomial at most twice its value at one.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CircleStability
open Readout Resonance Register Offset Apparatus Grouped

open Real PhaseCircle
variable {I J : Type} [Fintype I] [Fintype J]
variable {w a : I → ℝ} {v b : J → ℝ} {m n k : ℕ} {u t x : ℝ}


theorem budget (p : n ≤ m) (h : 1 ≤ u) (q : 2*(u-1)*(m:ℝ)^2 ≤ 1) :
    kernel u n ≤ 2*(n:ℝ)^2 ∧
    kernel u (n+1) - kernel u n ≤ 4*(n:ℝ)+2 := by
  induction n with
  | zero => norm_num [kernel]
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    have z : kernel u (n+1) ≤ 2*(((n+1:ℕ):ℝ))^2 := by
      push_cast
      linarith only [a,b]
    have y : kernel u (n+1) ≤ 2*(m:ℝ)^2 :=
      z.trans (by gcongr)
    refine ⟨z,?_⟩
    rw [kernel,Nat.cast_add,Nat.cast_one]
    linarith only [b,q,mul_le_mul_of_nonneg_left y (sub_nonneg.mpr h)]

def excess (m : ℕ) (w a : I → ℝ) :=
  average w a m - (m:ℝ)*∑ i, w i

theorem nonneg (g : Admissible m w a) : 0 ≤ excess m w a :=
  sub_nonneg.mpr (lower g.moments le_rfl)

end ClockNetwork.CircleStability

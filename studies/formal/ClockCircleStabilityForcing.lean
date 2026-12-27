import Formal.ClockCircleStabilityCalendar

/-!
The divided-difference comparison also runs backwards. Its recurrence is forced by partial sums of nonnegative overlaps, each bounded by the final excess.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CircleStability
open Readout Resonance Register Offset Apparatus Grouped

open Real PhaseCircle
variable {I J : Type} [Fintype I] [Fintype J]
variable {w a : I → ℝ} {v b : J → ℝ} {m n k : ℕ} {u t x : ℝ}
open ToneRead (spin)
open scoped ComplexConjugate
variable (w a : I → ℝ) (v b : J → ℝ) in
def difference (u : ℝ) (n : ℕ) :=
  test w a u n - test v b u n


def Positive (m : ℕ) (w a : I → ℝ) :=
  ∀ j, 0 < j → j < m → 0 ≤ moment w a j

theorem increase (g : Positive m w a) (q : n < m) :
    excess n w a ≤ excess (n+1) w a := by
  have z : 0 ≤ ∑ j ∈ range n, moment w a (j+1) :=
    sum_nonneg fun j h => g _ (Nat.succ_pos _) (by have := mem_range.mp h;omega)
  rw [excess,excess,Nat.cast_succ]
  linarith only [z,PhaseCircle.step w a n]

theorem partial_le (g : Positive m w a) (p : n ≤ m) :
    excess n w a ≤ excess m w a := by
  induction m, p using Nat.le_induction with
  | base => exact le_rfl
  | succ l h ih =>
    refine (ih (fun j a b => g j a (by omega))).trans (increase g (by omega))

theorem forcing (h : 1 < u) (e : Rule m v b) (c : ∑ i, w i = ∑ j, v j) (q : n < m) :
    difference w a v b u (n+2) =
      2*u*difference w a v b u (n+1) - difference w a v b u n + 2*excess (n+1) w a := by
  simp only [difference,excess,evolve h,exact_mean e.cancels q,← c]
  ring

theorem excess_first (w a : I → ℝ) : excess 1 w a = 0 := by
  simp [excess,PhaseCircle.average,kernel]

theorem begins (h : 1 < u) (p : 2 ≤ m) (e : Rule m v b)
    (c : ∑ i, w i = ∑ j, v j) :
    difference w a v b u 2 = 0 ∧ difference w a v b u 3 = 2*excess 2 w a := by
  have x : difference w a v b u 0 = 0 := by simp [difference,PhaseCircle.test,divided,kernel]
  have y : difference w a v b u 1 = 0 := by simp [difference,PhaseCircle.test,divided,kernel]
  have z : difference w a v b u 2 = 0 := by
    rw [forcing h e c (by omega : 0 < m),x,y,excess_first]
    ring
  refine ⟨z,?_⟩
  rw [forcing h e c (by omega : 1 < m),y,z]
  ring

theorem twice (p : 3 ≤ m) (g : Positive m w a) :
    2*excess 2 w a ≤ excess m w a := by
  have x := PhaseCircle.step w a 1
  have y := PhaseCircle.step w a 2
  rw [sum_range_one] at x
  rw [sum_range_succ,sum_range_one] at y
  apply le_trans _ (partial_le g p)
  have z := excess_first w a
  norm_num [excess] at x y z ⊢
  linarith only [x,y,z,g 2 (by decide) (by omega)]

end ClockNetwork.CircleStability

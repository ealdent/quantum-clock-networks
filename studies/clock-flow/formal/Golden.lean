import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination

/-! A two-letter sequence selected by the logarithmic shifts.
It rotates an interval of length a+1, with a the golden ratio. -/
noncomputable section
namespace ClockFlow.Golden
open Finset
variable {a x y r : ℝ} {n j : ℕ}

structure Ratio (a : ℝ) : Prop where
  pos : 0 < a
  sq : a^2 = a+1

theorem example_ratio : Ratio ((1+Real.sqrt 5)/2) := by
  exact ⟨by positivity,by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]⟩

theorem Ratio.lower (g : Ratio a) : 1 < a := by nlinarith [g.pos,g.sq]
theorem Ratio.upper (g : Ratio a) : a < 2 := by nlinarith [g.sq]

def Band (a x : ℝ) := 0 ≤ x ∧ x ≤ a+1
def turn (a x : ℝ) := if x < 1 then x+a else x-1
def walk (a : ℝ) (n : ℕ) (x : ℝ) := (turn a)^[n] x

@[simp] theorem start (a x : ℝ) : walk a 0 x = x := rfl
theorem advance (a : ℝ) (n : ℕ) (x : ℝ) :
    walk a (n+1) x = turn a (walk a n x) := Function.iterate_succ_apply' _ _ _
theorem concat (a : ℝ) (n j : ℕ) (x : ℝ) :
    walk a (n+j) x = walk a n (walk a j x) := Function.iterate_add_apply _ _ _ _

theorem Band.step (h : Band a x) (g : Ratio a) : Band a (turn a x) := by
  unfold turn
  split <;> constructor <;> linarith [g.pos,h.1,h.2]

theorem Band.stay (h : Band a x) (g : Ratio a) (n : ℕ) : Band a (walk a n x) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [advance]; exact ih.step g

theorem net_shift (a x : ℝ) (n : ℕ) :
    ∃ m : ℕ, m ≤ n ∧ walk a n x = x+n*a-m*(a+1) := by
  induction n with
  | zero => exact ⟨0,le_rfl,by simp⟩
  | succ n ih =>
    obtain ⟨m,l,v⟩ := ih
    rw [advance,turn]
    split
    · exact ⟨m,by omega,by rw [v,Nat.cast_succ]; ring⟩
    · exact ⟨m+1,by omega,by rw [v,Nat.cast_succ,Nat.cast_succ]; ring⟩

end ClockFlow.Golden

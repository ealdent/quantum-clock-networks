import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring

/- A system with a pointer basis ι. One tick matrix relates each pair of
   neighbouring dial readings. A frame is now allowed to change only the
   phase of each pointer state at each reading. This is the freedom left
   when the pointer values, and nothing else, are declared to be the
   same at different readings. -/
namespace Pointer
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Accumulated relation between reading 0 and reading k. -/
noncomputable def run (u : ℕ → Matrix ι ι ℂ) : ℕ → Matrix ι ι ℂ
  | 0 => 1
  | k+1 => u k * run u k

/-- A frame that relates two laws step by step relates their
    accumulated relations at the two ends. -/
theorem intertwine (u u' g : ℕ → Matrix ι ι ℂ)
    (step : ∀ k, u' k * g k = g (k+1) * u k) (n : ℕ) :
    run u' n * g 0 = g n * run u n := by
  induction n with
  | zero => simp [run]
  | succ n ih => rw [run, run, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, step n, Matrix.mul_assoc]

/-- **Records fix the probabilities.** Under a change of the pointer
    phases at every reading, the size of every amplitude between a
    pointer value at one reading and a pointer value at another is
    unchanged. -/
theorem transition (u u' : ℕ → Matrix ι ι ℂ) (d : ℕ → ι → ℂ) (unit : ∀ k j, ‖d k j‖ = 1)
    (step : ∀ k, u' k * diagonal (d k) = diagonal (d (k+1)) * u k) (n : ℕ) (j i : ι) :
    ‖run u' n j i‖ = ‖run u n j i‖ := by
  have e := congrFun (congrFun (intertwine u u' (fun k => diagonal (d k)) step n) j) i
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at e
  have n1 := congrArg norm e
  rw [norm_mul, norm_mul, unit, unit, mul_one, one_mul] at n1
  exact n1

/-- **Interference survives.** Four amplitudes on a rectangle of pointer
    values combine into a relation that no change of pointer phases can
    alter. Dividing out gives the relative phase of two paths. -/
theorem rectangle (a a' : Matrix ι ι ℂ) (d e : ι → ℂ)
    (step : a' * diagonal d = diagonal e * a) (hd : ∀ j, d j ≠ 0) (i i' j j' : ι) :
    a' i j * a' i' j' * (a i j' * a i' j) = a i j * a i' j' * (a' i j' * a' i' j) := by
  have r (p q : ι) : a' p q * d q = e p * a p q := by
    have t := congrFun (congrFun step p) q
    rwa [Matrix.mul_diagonal, Matrix.diagonal_mul] at t
  have key : a' i j * a' i' j' * (a i j' * a i' j) * (d j * d j') =
      a i j * a i' j' * (a' i j' * a' i' j) * (d j * d j') := by
    calc a' i j * a' i' j' * (a i j' * a i' j) * (d j * d j')
        = (a' i j * d j) * (a' i' j' * d j') * (a i j' * a i' j) := by ring
      _ = (e i * a i j) * (e i' * a i' j') * (a i j' * a i' j) := by rw [r, r]
      _ = a i j * a i' j' * ((e i * a i j') * (e i' * a i' j)) := by ring
      _ = a i j * a i' j' * ((a' i j' * d j') * (a' i' j * d j)) := by rw [← r, ← r]
      _ = a i j * a i' j' * (a' i j' * a' i' j) * (d j * d j') := by ring
  exact mul_right_cancel₀ (mul_ne_zero (hd j) (hd j')) key

/-- The same relation between any two readings of the dial. -/
theorem interference (u u' : ℕ → Matrix ι ι ℂ) (d : ℕ → ι → ℂ) (unit : ∀ k j, ‖d k j‖ = 1)
    (step : ∀ k, u' k * diagonal (d k) = diagonal (d (k+1)) * u k) (n : ℕ) (i i' j j' : ι) :
    run u' n i j * run u' n i' j' * (run u n i j' * run u n i' j) =
      run u n i j * run u n i' j' * (run u' n i j' * run u' n i' j) := by
  apply rectangle (run u n) (run u' n) (d 0) (d n)
    (intertwine u u' (fun k => diagonal (d k)) step n)
  intro j0 z
  have := unit 0 j0
  rw [z, norm_zero] at this
  exact zero_ne_one this

#print axioms intertwine
#print axioms transition
#print axioms rectangle
#print axioms interference
end Pointer

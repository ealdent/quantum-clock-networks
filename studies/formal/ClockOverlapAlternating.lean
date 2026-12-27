import Formal.ClockOverlapReadAll

/-! Without the ground-state premise an arbitrary pair law with
specified marginals has two degrees of freedom. Construct strictly
positive examples on all allowed edges. Each bank has weight two
per legal pattern. Divide by four times the cell count to normalize. -/
noncomputable section
namespace ClockNetwork.Overlap.Network
open Finset Classical
variable {V : Type} [Fintype V]

open Resident
open Resident.Ring (Legal coords stripe turn)
open Resident.Ring.Panel (shift)
variable {n : ℕ} [NeZero n] {B K : Table (Legal n)}

def color (a : Legal n) := obstructed a.val

theorem other_color (h : 2 ≤ n) (a : Legal n) :
    color (shift a) = !color a ∧ color (shift.symm a) = !color a := by
  have t (x : Legal n) : color (shift x) = !color x := by
    rw [color,Book.in_place h,reversed]
    rfl
  have s := t (shift.symm a)
  rw [Equiv.apply_symm_apply] at s
  exact ⟨t _,by rw [s,Bool.not_not]⟩

def adjust (p : Bool → ℝ) : Table (Legal n) := fun a b =>
  if b = shift a then 1 + p (color a)
  else if b = shift.symm a then 1 - p (color a) else 0

section
omit [NeZero n]

theorem supported (p : Bool → ℝ) : OnCycle shift (adjust (n := n) p) := by
  intro i j a b
  simp [adjust,a,b]

theorem interior {p : Bool → ℝ} (t : ∀ b, |p b| < 1) (i j : Legal n) :
    0 < adjust p i j ↔ j = shift i ∨ j = shift.symm i := by
  have z := abs_lt.mp (t (color i))
  unfold adjust
  split_ifs with a b
  · exact iff_of_true (by linarith) (Or.inl a)
  · exact iff_of_true (by linarith) (Or.inr b)
  · simp [a,b]

theorem valid {p : Bool → ℝ} (t : ∀ b, |p b| < 1) :
    Nonneg (adjust (n := n) p) := by
  intro i j
  have z := abs_lt.mp (t (color i))
  unfold adjust
  split_ifs <;> linarith

end

theorem uniform_rows (h : 2 ≤ n) (p : Bool → ℝ) (a : Legal n) :
    row (adjust p) a = 2 := by
  rw [split_row (separate h) (supported p)]
  simp only [adjust,if_true,if_neg (Ne.symm (separate h a))]
  ring

theorem uniform_cols (h : 2 ≤ n) (p : Bool → ℝ) (a : Legal n) :
    ∑ b, adjust p b a = 2 := by
  have k : a ≠ shift (shift a) := by
    intro t
    exact separate h a (shift.apply_eq_iff_eq_symm_apply.mp t.symm)
  change row (fun i j => adjust p j i) a = _
  rw [split_row (separate h) (reverse (supported p))]
  simp only [adjust,Equiv.apply_symm_apply,Equiv.symm_apply_apply,if_true,if_neg k,
    (other_color h a).1,(other_color h a).2]
  ring

theorem different (h : 2 ≤ n) (p : Bool → ℝ) (t : p ≠ 0) :
    adjust (n := n) p ≠ adjust 0 := by
  intro e
  have k (a : Legal n) : p (color a) = 0 := by
    simpa [adjust] using congrFun (congrFun e a) (shift a)
  let a : Legal n := coords (true,0)
  have j := k (shift a)
  rw [(other_color h a).1] at j
  apply t
  funext b
  have z := k a
  cases c : color a <;> rw [c] at z j <;> cases b <;> first | exact z | exact j

end ClockNetwork.Overlap.Network

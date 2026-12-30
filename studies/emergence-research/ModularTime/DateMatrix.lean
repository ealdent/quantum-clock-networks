import ModularTime.PositiveLines
import ModularTime.Lueders
import Mathlib.Data.Matrix.Basic

noncomputable section
namespace ModularTime.Words
variable {A : Type*} [Ring A] {S : Set A} {a b : A} {m n i j : ℕ}

open Finset
variable {D F : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

abbrev Mat (D : Type*) := Matrix D D ℂ

theorem osc_add (x y t : ℝ) : osc (x+y) t = osc x t * osc y t := by
  unfold osc
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

def date (E : D → ℝ) (t : ℝ) : Mat D →+* Mat D where
  toFun a := Matrix.of (fun i j => osc (E j-E i) t * a i j)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add]
  map_one' := by
    ext i j
    simp only [Matrix.of_apply,Matrix.one_apply]
    split
    · subst j; simp [osc]
    exact mul_zero _
  map_mul' x y := by
    ext i j
    simp only [Matrix.of_apply,Matrix.mul_apply,Finset.mul_sum]
    refine sum_congr rfl (fun k _ => ?_)
    have h := osc_add (E k-E i) (E j-E k) t
    rw [show E k-E i+(E j-E k) = E j-E i by ring] at h
    rw [h]
    ring

theorem dated (E : D → ℝ) (t : ℝ) (M : Mat D) (i j : D) :
    date E t M i j = osc (E j-E i) t * M i j := rfl

theorem date_zero (E : D → ℝ) (M : Mat D) : date E 0 M = M := by
  ext
  simp [dated,osc]

theorem date_add (E : D → ℝ) (M : Mat D) (s t : ℝ) :
    date E s (date E t M) = date E (s+t) M := by
  ext
  rw [dated,dated,dated,← mul_assoc]
  congr 1
  unfold osc
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

def readAt (g : D) : Mat D →+ ℂ where
  toFun a := a g g
  map_zero' := rfl
  map_add' _ _ := rfl

theorem at_rest (E : D → ℝ) (g : D) (X Y : Mat D) (t : ℝ) :
    readAt g (Y*date E t X) = readAt g (date E (-t) Y * X) := by
  change (Y * date E t X) g g = (date E (-t) Y * X) g g
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine sum_congr rfl (fun i _ => ?_)
  rw [dated,dated]
  have e : osc (E g-E i) t = osc (E i-E g) (-t) := by
    unfold osc
    congr 1
    push_cast
    ring
  rw [e]
  ring
end ModularTime.Words

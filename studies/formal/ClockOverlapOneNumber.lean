import Formal.ClockOverlapAlternating

/-! One fixed, possibly nonlocal, scalar expectation cannot identify
the table. This also covers the probability of any single selected
yes/no outcome. -/
noncomputable section
namespace ClockNetwork.Overlap.Network
open Finset Classical
variable {V : Type} [Fintype V]

open Resident
open Resident.Ring (Legal coords stripe turn)
open Resident.Ring.Panel (shift)
variable {n : ℕ} [NeZero n] {B K : Table (Legal n)}

def average (f K : Table V) := ∑ i, ∑ j, f i j * K i j

def coefficient (f : Table (Legal n)) (b : Bool) :=
  ∑ i, if color i = b then f i (shift i) - f i (shift.symm i) else 0

theorem two_parameters (h : 2 ≤ n) (p : Bool → ℝ) (f : Table (Legal n)) :
    average f (adjust p) - average f (adjust 0) =
    coefficient f false * p false + coefficient f true * p true := by
  rw [average,average,← sum_sub_distrib,coefficient,coefficient,sum_mul,sum_mul,← sum_add_distrib]
  have weight (r : Bool → ℝ) (i : Legal n) :
      ∑ j, f i j * adjust r i j =
      f i (shift i) * (1 + r (color i)) + f i (shift.symm i) * (1 - r (color i)) := by
    have s : OnCycle shift (fun a b => f a b * adjust r a b) :=
      fun a b u v => mul_eq_zero_of_right (f a b) (supported r a b u v)
    simpa only [adjust,if_true,if_neg (Ne.symm (separate h i))] using
      split_row (separate h) s i
  refine sum_congr rfl fun i _ => ?_
  rw [weight,weight]
  cases color i <;> simp <;> ring

theorem kernel_pair (a b : ℝ) :
    ∃ p : Bool → ℝ, (∀ i, |p i| < 1) ∧ p ≠ 0 ∧ a * p false + b * p true = 0 := by
  by_cases u : a = 0
  · exact ⟨fun i => if i then 0 else 1/2,by intro i; cases i <;> norm_num,
      fun e => by have := congrFun e false; norm_num at this,by simp [u]⟩
  let d := |a| + |b| + 1
  have da : |a| < d := by unfold d; linarith [abs_nonneg b]
  have db : |b| < d := by unfold d; linarith [abs_nonneg a]
  have z := lt_of_le_of_lt (abs_nonneg a) da
  refine ⟨fun i => if i then a/d else -(b/d),?_,?_,?_⟩
  · intro i
    cases i <;> simp [abs_div,abs_of_pos z,div_lt_one z,da,db]
  · intro e
    have k : a/d = 0 := congrFun e true
    exact (div_ne_zero u z.ne') k
  · simp only [Bool.false_eq_true,if_false,if_true]
    ring

theorem one_number (h : 2 ≤ n) (f : Table (Legal n)) :
    ∃ p : Bool → ℝ, (∀ b, |p b| < 1) ∧ adjust (n := n) p ≠ adjust 0 ∧
      Same shift (adjust (n := n) 0) (adjust p) ∧ average f (adjust p) = average f (adjust 0) := by
  obtain ⟨p,t,w,z⟩ := kernel_pair (coefficient f false) (coefficient f true)
  exact ⟨p,t,different h p w,
    ⟨supported _,supported _,fun _ => by rw [uniform_rows h,uniform_rows h],
      fun _ => by rw [uniform_cols h,uniform_cols h]⟩,
    sub_eq_zero.mp ((two_parameters h p f).trans z)⟩

end ClockNetwork.Overlap.Network

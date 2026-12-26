import Formal.ClockOverlapMass

/-! Use a fixed set of spatially separated diagonal comparisons
on one pair of banks. A forward pair gives no discrepancies. On a
reverse pair the only possible discrepancies are the two positions
incident on its failed bond. No state assumption is needed. -/
noncomputable section
namespace ClockNetwork.Overlap.Network
open Finset Classical
variable {V : Type} [Fintype V]

open Resident
open Resident.Ring (Legal coords stripe turn)
open Resident.Ring.Panel (shift)
variable {n : ℕ} [NeZero n] {B K : Table (Legal n)}

open Resident.Ring (back ahead)

def tally (w : Fin n → ℝ) (a b : Legal n) :=
  ∑ k, if mismatch k a b then w k else 0

omit [NeZero n] in
theorem forward (w : Fin n → ℝ) (a : Legal n) : tally w a (shift a) = 0 :=
  sum_eq_zero fun _ _ => if_neg fun t => t rfl

theorem backward (h : 2 ≤ n) (w : Fin n → ℝ) (a : Legal n) :
    tally w a (shift.symm a) = w (Book.site a) + w (back (Book.site a)) := by
  have u (k : Fin n) : mismatch k a (shift.symm a) ↔
      k = Book.site a ∨ k = back (Book.site a) := by
    rw [detects h,← Ring.before_iff]
    exact or_congr eq_comm eq_comm
  rw [tally,← sum_subset (subset_univ ({Book.site a,back (Book.site a)} : Finset _))
    (by intro k _ t; simp at t; simp [u,t]),sum_pair (Ne.symm (Ring.sep h _).1)]
  simp [u]

def Reads (w : Fin n → ℝ) :=
  ∀ a b : Legal n, b = shift a ∨ b = shift.symm a →
    tally w a b = if b = shift.symm a then 1 else 0

theorem reads_iff (h : 2 ≤ n) (w : Fin n → ℝ) :
    Reads w ↔ ∀ i, w i + w (back i) = 1 := by
  constructor
  · intro t i
    have s := t (coords (true,i)) _ (Or.inr rfl)
    rw [backward h,Book.site,Equiv.symm_apply_apply,if_pos rfl] at s
    exact s
  · intro s a b p
    rcases p with rfl|rfl
    · rw [forward,if_neg (separate h _)]
    · rw [backward h,s,if_pos rfl]

theorem half (h : 2 ≤ n) : Reads (fun _ : Fin n => 1/2) := by
  rw [reads_iff h]
  intro _
  norm_num

/-- The same sum of local probabilities gives the total negative
weight with arbitrary hidden sectors and any admissible table. -/
theorem local_sum (s : OnCycle shift K) (w : Fin n → ℝ) (t : Reads w) :
    ∑ k, w k * prob k K = ∑ a, K a (shift.symm a) := by
  simp only [prob,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,sum_eq_single (shift.symm i)]
  · have r := t i _ (Or.inr rfl)
    rw [if_pos rfl] at r
    calc
      _ = tally w i (shift.symm i) * K i (shift.symm i) := by
        rw [tally,sum_mul]
        exact sum_congr rfl fun j _ => by split <;> simp
      _ = _ := by rw [r,one_mul]
  · intro j _ d
    by_cases z : j = shift i
    · subst j
      have e (k : Fin n) : ¬mismatch k i (shift i) := fun u => u rfl
      simp [e]
    · simp [s _ _ z d]
  · simp

/-- If a site and its predecessor both go unmeasured, a reverse
pair has exactly the same discrepancy vector as a forward one. -/
theorem missed (h : 2 ≤ n) (S : Finset (Fin n)) (i : Fin n) (p : i ∉ S) (q : back i ∉ S) :
    ∃ a : Legal n, shift.symm a ≠ shift a ∧
      ∀ k ∈ S, (mismatch k a (shift a) ↔ mismatch k a (shift.symm a)) := by
  refine ⟨coords (true,i),Ne.symm (separate h _),?_⟩
  intro k r
  have m : ¬ mismatch k (coords (true,i)) (shift (coords (true,i))) := fun t => t rfl
  rw [detects h,Book.site,Equiv.symm_apply_apply,← Ring.before_iff]
  change _ ↔ (i = k ∨ back i = k)
  exact iff_of_false m (by rintro (t|t); exact p (t.symm ▸ r); exact q (t.symm ▸ r))

end ClockNetwork.Overlap.Network

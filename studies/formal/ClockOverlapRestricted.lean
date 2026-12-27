import Formal.ClockOverlapStrands

/-! The sum of comparisons restricted to the original allowed sector.
We use the genuine local support first. Diagonalising the graph is
unnecessary. Both optional orderings commute with its Laplacian. -/
noncomputable section
namespace ClockNetwork.Overlap.RingPair
open Wire Resident Finset Classical
open Pair (Row)
open Resident.Ring (turn)
variable {n : ℕ}

def link (r s : Row n) := Admitted r ∧ Admitted s ∧ touch r s
def H (f : Row n → ℂ) (r : Row n) := ∑ s, if link r s then f r - f s else 0

theorem flip_link (r s : Row n) : link r s ↔ link s r := by
  unfold link touch
  tauto

theorem formula (h : 2 ≤ n) (f : Row n → ℂ) (r : Row n) :
    H f r = if Admitted r then 2 * f r - f (both turn r) - f (both turn.symm r) else 0 := by
  by_cases k : Admitted r
  · have t : both turn r ≠ both turn.symm r :=
      fun e => (Ring.alternatives h _ k.1).2.2 (congrArg (fun u : Row n => u.1.flags) e)
    simp only [H,link,k,true_and,exactly h k,if_true]
    rw [← sum_subset (subset_univ ({both turn r,both turn.symm r} : Finset _)) (by
      intro a _ ne; simp at ne; simp [ne.1,ne.2]),sum_pair t]
    simp
    ring
  · simp [H,link,k]

theorem forward (h : 2 ≤ n) (f : Row n → ℂ) :
    H (f ∘ both turn) = H f ∘ both turn := by
  funext r
  have t : Admitted (both turn r) ↔ Admitted r := by
    refine ⟨fun k => ?_,fun k => (complete h k).1⟩
    exact (both turn).symm_apply_apply r ▸ (behind h k).1
  rw [Function.comp_apply,formula h,formula h]
  change (if Admitted r then 2 * f (both turn r) - f (both turn (both turn r)) -
    f (both turn ((both turn).symm r)) else 0) =
    if Admitted (both turn r) then 2 * f (both turn r) - f (both turn (both turn r)) -
    f ((both turn).symm (both turn r)) else 0
  simp [t]

theorem backward (h : 2 ≤ n) (f : Row n → ℂ) :
    H (f ∘ both turn.symm) = H f ∘ both turn.symm := by
  have t := forward h (f ∘ (both turn).symm)
  rw [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] at t
  funext r
  have e := congrFun t ((both turn).symm r)
  rw [Function.comp_apply,Equiv.apply_symm_apply] at e
  exact e.symm

theorem fixed_wave (h : 2 ≤ n) {f : Row n → ℂ} (t : Matches f)
    (k : ∀ r, ¬ Admitted r → f r = 0) :
    H f = 0 ∧ f ∘ both turn = f ∧ f ∘ both turn.symm = f := by
  have u : f ∘ both turn = f := by
    funext r
    by_cases a : Admitted r
    · exact ((either h f).mp t _ a).symm
    · have b : ¬ Admitted (both turn r) := fun d =>
        a ((both turn).symm_apply_apply r ▸ (behind h d).1)
      rw [Function.comp_apply,k r a,k _ b]
  have v : f ∘ both turn.symm = f := by
    funext r
    have m := congrFun u ((both turn).symm r)
    rw [Function.comp_apply,Equiv.apply_symm_apply] at m
    exact m.symm
  refine ⟨?_,u,v⟩
  funext r
  rw [formula h,show f (both turn r) = f r from congrFun u r,
    show f (both turn.symm r) = f r from congrFun v r]
  split <;> simp [two_mul]

end ClockNetwork.Overlap.RingPair

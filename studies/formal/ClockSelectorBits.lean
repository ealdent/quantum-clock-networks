import Formal.ClockRegisterSix

/-!
A line of m cells. Forbid a zero immediately before a one.
At a candidate boundary only its two immediate neighbors
determine whether the middle bit can flip.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {m : ℕ}

abbrev Cut (m : ℕ) := Fin (m+1)
def before (k : Cut m) (i : Fin m) : Bool := decide (i.val < k.val)

def FollowsBit (i j : Fin m) := i.val+1 = j.val
def Fault (a : Bits m) (i j : Fin m) :=
  FollowsBit i j ∧ a i = false ∧ a j = true

def Enabled (a : Bits m) (i : Fin m) :=
  (∀ j, FollowsBit j i → a j = true) ∧
  (∀ j, FollowsBit i j → a j = false)

theorem fault_free (k : Cut m) (i j : Fin m) : ¬ Fault (before k) i j := by
  simp only [Fault,FollowsBit,before,decide_eq_false_iff_not,decide_eq_true_eq]
  omega

theorem no_increase (a : Bits m) (h : ∀ i j, ¬Fault a i j)
    (i j : Fin m) (p : i.val ≤ j.val) (z : a i = false) : a j = false := by
  induction j using (measure (fun j : Fin m => j.val)).wf.induction with
  | h j ih =>
    by_cases e : i.val = j.val
    · rwa [← Fin.ext e]
    let k : Fin m := ⟨j.val-1,by omega⟩
    have w : k.val+1 = j.val := by simp only [k]; omega
    have d : a k = false := ih k (show k.val < j.val by omega) (by omega)
    cases b : a j
    · rfl
    exact False.elim (h k j ⟨w,d,b⟩)

theorem front (a : Bits m) (h : ∀ i j, ¬Fault a i j) :
    ∃ k : Cut m, a = before k := by
  let s := univ.filter fun i => a i = false
  by_cases ne : s.Nonempty
  · obtain ⟨r,e,f⟩ := exists_min_image s Fin.val ne
    refine ⟨r.castSucc,?_⟩
    funext i
    have z := (mem_filter.mp e).2
    by_cases b : i.val < r.val
    · have k : a i = true := by
        cases c : a i
        · exact False.elim (b.not_ge (f i (mem_filter.mpr ⟨mem_univ _,c⟩)))
        rfl
      simp [before,b,k]
    simp [before,b,no_increase a h r i (le_of_not_gt b) z]
  refine ⟨Fin.last m,?_⟩
  funext i
  have k : a i = true := by
    cases c : a i
    · exact False.elim (ne ⟨i,mem_filter.mpr ⟨mem_univ _,c⟩⟩)
    rfl
  simp [before,k]

theorem front_inj : Function.Injective (before (m:=m)) := by
  intro i j h
  by_cases b : i.val = j.val
  · exact Fin.ext b
  have y (a b : Cut m) (g : a.val < b.val) : before a ≠ before b := by
    intro k
    have d := congrFun k ⟨a.val,by omega⟩
    simp [before,g] at d
  exact False.elim ((lt_or_gt_of_ne b).elim (fun p => y _ _ p h) (fun p => y _ _ p h.symm))

end ClockNetwork.Selection

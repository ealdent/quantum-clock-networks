import Formal.ClockSelectorBits

/-!
The local boundary test connects consecutive allowed strings.
The use of the two neighbors in the rule is essential for
preventing spurious moves into forbidden strings.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {m : ℕ}

def toggle (i : Fin m) (a : Bits m) := Function.update a i (!a i)

theorem at_start (i : Fin m) : Enabled (before i.castSucc) i := by
  unfold Enabled FollowsBit
  constructor <;> intro j h <;> simp only [before,Fin.coe_castSucc,decide_eq_true_eq,
    decide_eq_false_iff_not] <;> omega

theorem at_end (i : Fin m) : Enabled (before i.succ) i := by
  unfold Enabled FollowsBit
  constructor <;> intro j h <;> simp only [before,Fin.val_succ,decide_eq_true_eq,
    decide_eq_false_iff_not] <;> omega

theorem enabled_iff (k : Cut m) (i : Fin m) :
    Enabled (before k) i ↔ k = i.castSucc ∨ k = i.succ := by
  refine ⟨fun h => ?_,by rintro (rfl|rfl); exact at_start _; exact at_end _⟩
  have a : i.val ≤ k.val := by
    by_contra! b
    let j : Fin m := ⟨i.val-1,by omega⟩
    have z := h.1 j (by change i.val-1+1 = i.val; omega)
    simp only [before,j,decide_eq_true_eq] at z
    omega
  have d : k.val ≤ i.val+1 := by
    by_contra! b
    let j : Fin m := ⟨i.val+1,by omega⟩
    have z := h.2 j rfl
    simp only [before,j,decide_eq_false_iff_not] at z
    omega
  simp only [Fin.ext_iff,Fin.val_succ,Fin.coe_castSucc]
  omega

theorem forward_edge (i : Fin m) : toggle i (before i.castSucc) = before i.succ := by
  funext j
  by_cases k : j = i
  · subst j; simp [toggle,before]
  unfold toggle
  rw [Function.update_of_ne k]
  simp only [before,Fin.coe_castSucc,Fin.val_succ,decide_eq_decide]
  have := mt Fin.ext k
  omega

theorem toggle_twice (i : Fin m) (a : Bits m) : toggle i (toggle i a) = a := by
  simp [toggle]

theorem backward_edge (i : Fin m) : toggle i (before i.succ) = before i.castSucc := by
  rw [← forward_edge,toggle_twice]

theorem switch_invariant (i : Fin m) (a : Bits m) : Enabled (toggle i a) i ↔ Enabled a i := by
  have l (j : Fin m) (p : FollowsBit i j ∨ FollowsBit j i) : toggle i a j = a j := by
    have k : j ≠ i := by intro e; subst j; simp [FollowsBit] at p
    exact Function.update_of_ne k ..
  exact ⟨fun h => ⟨fun j p => (l j (.inr p)).symm.trans (h.1 j p),
    fun j p => (l j (.inl p)).symm.trans (h.2 j p)⟩,
    fun h => ⟨fun j p => (l j (.inr p)).trans (h.1 j p),
    fun j p => (l j (.inl p)).trans (h.2 j p)⟩⟩

end ClockNetwork.Selection

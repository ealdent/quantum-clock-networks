import Formal.ClockChallengeTranslate

/-!
The decrement of an upper tail is precisely one child coset.
Its disjointness from the next tail uses integer independence.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Challenge
open Readout Resonance Register Offset Apparatus Storage

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {n : ℕ} {g : Fin n → ℝ}

variable (j : Fin n) (x : ℝ)

theorem within : tailSet g j x ⊆ coset g j.val x := by
  rintro y ⟨m,h,_,a⟩
  exact ⟨m,h,a⟩

theorem split_tail : tailSet g j x = coset g (j.val+1) x ∪ tailSet g j (x+g j) := by
  ext y
  constructor
  · rintro ⟨m,h,a,rfl⟩
    by_cases e : m j = 0
    · left
      refine ⟨m,?_,rfl⟩
      intro i r
      rcases Nat.lt_succ_iff.mp r |>.eq_or_lt with p|p
      · rwa [Fin.ext p]
      exact h i p
    right
    refine ⟨step m j (-1),preserves h _,?_,?_⟩
    · simp only [step,if_true]
      omega
    rw [change]
    push_cast
    ring
  rintro (⟨m,h,rfl⟩|⟨m,h,a,rfl⟩)
  · exact ⟨m,fun i p => h i (Nat.lt_succ_of_lt p),
      (h j (Nat.lt_succ_self j.val)).symm.le,rfl⟩
  refine ⟨step m j 1,preserves h _,?_,?_⟩
  · simp only [step,if_true]
    omega
  rw [change]
  push_cast
  ring

theorem separate (t : Independent g) :
    Disjoint (coset g (j.val+1) x) (tailSet g j (x+g j)) := by
  apply Set.disjoint_left.mpr
  rintro y ⟨m,h,rfl⟩ ⟨l,_,a,e⟩
  have z : m = step l j 1 := by
    apply unique t
    rw [change]
    push_cast
    linarith only [e]
  have b := h j (Nat.lt_succ_self j.val)
  rw [z] at b
  simp only [step,if_true] at b
  omega

end ClockNetwork.Challenge

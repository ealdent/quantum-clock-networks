import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Finset

namespace SwitchCuts

/-- Scalar parts of the two closest edits do not affect the commutator. -/
theorem obstruction {A : Type} [Ring A] [Algebra ℝ A] (U W : A)
    (a b c d : ℝ) :
    (a • (1 : A) + b • U) * (c • (1 : A) + d • W) -
    (c • (1 : A) + d • W) * (a • (1 : A) + b • U) =
      (b*d) • (U*W-W*U) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    one_mul, mul_one, smul_add, smul_sub, mul_comm c a, mul_comm d a, mul_comm c b, mul_comm d b]
  rw [sub_eq_sub_iff_add_eq_add]
  simp only [add_assoc, add_left_comm, add_comm]

theorem obstruction_iff {A : Type} [Ring A] [Algebra ℝ A] (U W : A)
    (different : U*W ≠ W*U) (a b c d : ℝ) :
    (a • (1 : A) + b • U) * (c • (1 : A) + d • W) =
    (c • (1 : A) + d • W) * (a • (1 : A) + b • U) ↔ b = 0 ∨ d = 0 := by
  rw [← sub_eq_zero, obstruction]
  constructor
  · intro h
    by_contra H
    have k : b*d ≠ 0 := fun t => H (mul_eq_zero.mp t)
    have q := congrArg (fun y : A => (b*d)⁻¹ • y) h
    simp only [smul_smul, inv_mul_cancel₀ k, one_smul, smul_zero] at q
    exact different (sub_eq_zero.mp q)
  · intro h
    rw [mul_eq_zero.mpr h, zero_smul]

variable {V E : Type} [Fintype V]

/-- out e f v means v lies on the side of e opposite f. -/
def mass (p : V → ℝ) (out : E → E → V → Bool) (e f : E) :=
  ∑ v, if out e f v then p v else 0

theorem away (p : V → ℝ) (nn : ∀ v, 0 ≤ p v)
    (out : E → E → V → Bool) (e f : E) :
    mass p out e f ≠ 0 ↔ ∃ v, 0 < p v ∧ out e f v = true := by
  constructor
  · intro hn
    by_contra he
    apply hn
    apply sum_eq_zero
    intro v _
    split
    · rename_i h
      exact le_antisymm (le_of_not_gt (fun z => he ⟨v,z,h⟩)) (nn v)
    · rfl
  · rintro ⟨v,pos,h⟩
    apply ne_of_gt
    unfold mass
    apply sum_pos'
    · intro i _
      split
      · exact nn i
      · exact le_rfl
    · exact ⟨v,mem_univ _,by simp [h,pos]⟩

/-- An adjacency characterization for a tree or any split system with the
    specified separation law. No enumeration of the edges is supplied. -/
theorem localized (p : V → ℝ) (nn : ∀ v, 0 ≤ p v)
    (out : E → E → V → Bool) (near : V → V → Prop)
    (law : ∀ v w, ¬ near v w ↔
      ∃ e f, e ≠ f ∧ out e f v = true ∧ out f e w = true) :
    (∀ e f, e ≠ f → mass p out e f * mass p out f e = 0) ↔
    ∀ v w, 0 < p v → 0 < p w → near v w := by
  constructor
  · intro h v w hv hw
    by_contra bad
    obtain ⟨e,f,ne,he,hf⟩ := (law v w).mp bad
    exact mul_ne_zero ((away p nn out e f).mpr ⟨v,hv,he⟩)
      ((away p nn out f e).mpr ⟨w,hw,hf⟩) (h e f ne)
  · intro ok e f ne
    by_contra bad
    obtain ⟨v,hv,he⟩ := (away p nn out e f).mp (left_ne_zero_of_mul bad)
    obtain ⟨w,hw,hf⟩ := (away p nn out f e).mp (right_ne_zero_of_mul bad)
    exact ((law v w).mpr ⟨e,f,ne,he,hf⟩) (ok v w hv hw)

/-- Even after correction, a physical bare switch is exact in all occupied
    clock blocks only when one side of that switch has zero mass. -/
theorem bare (p : ℝ) :
    (1-p)^2+p^2 = 1 ↔ p = 0 ∨ p = 1 := by
  rw [← sub_eq_zero]
  have t : (1-p)^2+p^2-1 = 2*(p*(p-1)) := by ring
  rw [t, mul_eq_zero, mul_eq_zero, sub_eq_zero]
  simp

#print axioms obstruction_iff
#print axioms away
#print axioms localized
#print axioms bare
end SwitchCuts

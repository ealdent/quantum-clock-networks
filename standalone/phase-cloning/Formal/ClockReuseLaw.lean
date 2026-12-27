import Formal.ClockReuse

/-!
For any distribution of diagrams, one Boolean controller detects
every directed loop with positive probability. It always has the zero
solution, so excess weights on different diagrams cannot cancel.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reuse

variable {V T B : Type}

variable {X : Type} [Fintype X] [Fintype V] [Fintype T] [Fintype B]
variable [DecidableEq V] [DecidableEq T]

def ways (r : Wires V T) (F : Control V T B) := Fintype.card {x // obeys r F x}

def score (μ : X → ℝ) (r : X → Wires V T) (F : Control V T B) :=
  ∑ x, μ x * ways (r x) F

omit [Fintype X] in
theorem ways_one (r : Wires V T) (F : Control V T B) :
    ways r F = 1 ↔ ∃! x, obeys r F x := by
  rw [ways,Fintype.card_eq_one_iff]
  constructor
  · rintro ⟨x,k⟩
    exact ⟨x.val,x.property,fun y hy => congrArg Subtype.val (k ⟨y,hy⟩)⟩
  rintro ⟨x,h,e⟩
  exact ⟨⟨x,h⟩,fun y => Subtype.ext (e y.val y.property)⟩

omit [Fintype X] [Fintype B] in
theorem at_least (r : Wires V T) : 1 ≤ ways r (broadcast V T) :=
  Fintype.card_pos_iff.mpr ⟨_,all_dark _⟩

omit [Fintype X] [Fintype B] in
theorem fails (r : Wires V T) (n : ¬ WellFounded (edge r)) :
    2 ≤ ways r (broadcast V T) :=
  Nat.lt_of_le_of_ne (at_least r) (Ne.symm (mt (fun p => one_test.mp ((ways_one ..).mp p)) n))

variable (μ : X → ℝ) (r : X → Wires V T)
variable (nn : ∀ x, 0 ≤ μ x) (total : ∑ x, μ x = 1)
include nn total

omit [Fintype B] in
theorem defect (P : X → Prop) (h : ∀ x, P x → ¬WellFounded (edge (r x))) :
    1 + (∑ x, if P x then μ x else 0) ≤ score μ r (broadcast V T) := by
  rw [← total,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases p : P x
  · have k : (2:ℝ) ≤ ways (r x) (broadcast V T) := by exact_mod_cast fails _ (h x p)
    rw [if_pos p,← mul_two]
    exact mul_le_mul_of_nonneg_left k (nn _)
  have k : (1:ℝ) ≤ ways (r x) (broadcast V T) := by exact_mod_cast at_least (r x)
  rw [if_neg p,add_zero]; exact le_mul_of_one_le_right (nn _) k

omit [Fintype B] in
theorem detected (z : score μ r (broadcast V T) = 1) :
    ∀ x, 0 < μ x → WellFounded (edge (r x)) := by
  intro x p; by_contra e
  have h := defect μ r nn total (· = x) (by rintro _ rfl; exact e)
  simp only [z,sum_ite_eq',mem_univ,if_true] at h; linarith

omit nn in
theorem exact_score (k : ∀ x, 0 < μ x → WellFounded (edge (r x)))
    (p : ∀ x, 0 ≤ μ x) (F : Control V T B) : score μ r F = 1 := by
  rw [← total,score]
  refine sum_congr rfl fun x _ => ?_
  rcases (p x).eq_or_lt with h|h
  · simp [← h]
  rw [(ways_one ..).mpr (unique (k x h) F),Nat.cast_one,mul_one]

omit [Fintype B] in
theorem reusable :
    (∀ (B : Type) [Fintype B] (F : Control V T B), score μ r F = 1) ↔
      ∀ x, 0 < μ x → WellFounded (edge (r x)) :=
  ⟨fun e => detected μ r nn total (e _ _),fun k _ _ F => exact_score μ r total k nn F⟩

end ClockNetwork.Reuse

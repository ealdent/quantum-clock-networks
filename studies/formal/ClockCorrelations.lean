import Formal.ClockConflict

/-!
A falsifiable prediction for repeated observations of order. If all
joint Boolean tests normalize, opposed routes in different trials
never coincide. Under independent repetition that collision becomes
typical whenever both individual direction probabilities are positive.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reuse

variable {V T B : Type}

open Relation
variable {X : Type} [Fintype X] [Fintype T] [DecidableEq T]
variable [Fintype V] [DecidableEq V]

def replicated (r : X → V → V → Prop) (x : T → X) : Wires V T := fun t => r (x t)

def iid (μ : X → ℝ) (x : T → X) := ∏ t, μ (x t)

omit [Fintype X] [Fintype V] [DecidableEq T] [DecidableEq V] [Fintype T] in
theorem collision {r : X → V → V → Prop} {x : T → X} {a b : T} {i j : V}
    (u : TransGen (r (x a)) i j) (v : TransGen (r (x b)) j i) :
    ¬WellFounded (edge (replicated r x)) := by
  apply impossible (i := i) (j := j)
  · exact u.mono fun _ _ h => ⟨a,h⟩
  exact v.mono fun _ _ h => ⟨b,h⟩

theorem exclusion (μ : (T → X) → ℝ) (r : X → V → V → Prop)
    (nn : ∀ x, 0 ≤ μ x) (tot : ∑ x, μ x = 1)
    (ok : score μ (replicated r) (broadcast V T) = 1) (i j : V) (a b : T) :
    probability μ (fun x => TransGen (r (x a)) i j ∧ TransGen (r (x b)) j i) = 0 := by
  apply sum_eq_zero
  intro x _
  split
  next e => exact le_antisymm (le_of_not_gt fun p =>
    collision e.1 e.2 (detected μ _ nn tot ok x p)) (nn _)
  rfl

omit [Fintype V] [DecidableEq V] in
theorem independent_sum (μ : X → ℝ) (tot : ∑ x, μ x = 1) :
    (∑ x : T → X, iid μ x) = 1 := by
  unfold iid
  rw [← Fintype.prod_sum (fun (_:T) x => μ x)]
  simp [tot]

omit [Fintype V] [DecidableEq V] in
theorem missed (μ : X → ℝ) (tot : ∑ x, μ x = 1) (P : X → Prop) :
    probability (iid μ) (fun x : T → X => ∀ t, ¬P (x t)) =
      (1 - probability μ P)^Fintype.card T := by
  let w (x : X) := if P x then 0 else μ x
  have z : (∑ x, w x) = 1 - probability μ P := by
    rw [eq_sub_iff_add_eq,probability,← sum_add_distrib,← tot]
    exact sum_congr rfl fun x _ => by unfold w; split <;> simp
  have e (x : T → X) :
      (@ite ℝ (∀ t, ¬P (x t)) (Classical.propDecidable _) (iid μ x) 0) = ∏ t, w (x t) := by
    by_cases h : ∀ t, ¬P (x t)
    · rw [if_pos h]; exact prod_congr rfl fun t _ => (if_neg (h t)).symm
    rw [if_neg h]
    obtain ⟨t,k⟩ := not_forall.mp h
    exact (prod_eq_zero (f := fun b => w (x b)) (mem_univ t) (if_pos (not_not.mp k))).symm
  rw [probability]
  simp only [e]
  rw [← Fintype.prod_sum (fun (_:T) x => w x),z,prod_const,card_univ]

theorem many_lower (μ : X → ℝ) (nn : ∀ x, 0 ≤ μ x) (tot : ∑ x, μ x = 1)
    (r : X → V → V → Prop) (i j : V) :
    2 - (1-route μ r i j)^Fintype.card T - (1-route μ r j i)^Fintype.card T ≤
      score (iid μ) (replicated r) (broadcast V T) := by
  let P (x : X) := TransGen (r x) i j
  let Q (x : X) := TransGen (r x) j i
  let crash (x : T → X) := (∃ a, P (x a)) ∧ ∃ b, Q (x b)
  have w (x : T → X) : 0 ≤ iid μ x := prod_nonneg fun _ _ => nn _
  have lower := defect _ (replicated r) w (independent_sum μ tot) crash (by
    rintro x ⟨⟨a,u⟩,b,v⟩; exact collision u v)
  refine le_trans ?_ lower
  have a (x : T → X) : iid μ x ≤
      (@ite ℝ (crash x) (Classical.propDecidable _) (iid μ x) 0) +
      (@ite ℝ (∀ t, ¬P (x t)) (Classical.propDecidable _) (iid μ x) 0) + (@ite ℝ (∀ t, ¬Q (x t)) (Classical.propDecidable _) (iid μ x) 0) := by
    by_cases u : ∃ a, P (x a) <;> by_cases v : ∃ b, Q (x b) <;>
      simp only [crash,← not_exists,u,v] <;> simp [w]
  have b := sum_le_sum (s := univ) (fun x _ => a x)
  rw [independent_sum _ tot,sum_add_distrib,sum_add_distrib] at b
  have s := missed (T := T) μ tot P
  have t := missed (T := T) μ tot Q
  change 2 - (1-probability μ P)^_ - (1-probability μ Q)^_ ≤ _
  rw [← s,← t]
  unfold probability
  dsimp only
  linarith

end ClockNetwork.Reuse

import Formal.ClockEvents

/-!
Every label is a partial matching. A weighted square inequality
limits the overlap across any such matching, even if its edges
cover only a small part of the two events.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork

variable {V B : Type} {G : SimpleGraph V} [DecidableEq V]

variable [Fintype V] [Fintype B]
variable {f : Policy G B} {S : Finset V} {P Q : Word G B → Prop} {i : V}

omit [DecidableEq V] [Fintype V] [Fintype B] in
theorem single_budget {X : Type} [Fintype X] (R : X → Prop) [DecidablePred R]
    (one : ∀ a b, R a → R b → a = b) (P : Prop) [dp : Decidable P] (h : ∀ a, R a → P) {c : ℝ} (n : 0 ≤ c) :
    (∑ a, if R a then c else 0) ≤ if P then c else 0 := by
  by_cases e : ∃ a, R a
  · obtain ⟨a,k⟩ := e
    rw [sum_eq_single_of_mem a (mem_univ _) (fun b _ t => if_neg (fun d => t (one b a d k))),
      if_pos k,if_pos (h a k)]
  push_neg at e
  simp only [e,if_false,sum_const_zero]
  split <;> first | exact le_rfl | exact n

/-- Crossing a single partial matching. The vertices reached by
erasing must lie in the larger event and leave the smaller one. -/
theorem flux_bound (f : Policy G B) (sub : ∀ x, P x → Q x)
    (toGap : ∀ x y, P x → Flip f i x y → Q y ∧ ¬P y) (a : ℝ) :
    2 * a * flux f P i ≤ a^2 * chance f P + (chance f Q - chance f P) := by
  rw [← chance_rest f sub,flux_expand,chance_sum,chance_sum]
  let R := fun x y => P x ∧ Flip f i x y
  let u := wave f univ
  have first : (∑ x, ∑ y, if R x y then (a*u x)^2 else 0) ≤
      a^2 * (∑ x, if P x then u x ^ 2 else 0) := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_ite,mul_zero,← mul_pow]
    exact single_budget (R x) (fun _ _ b c => b.2.unique c.2) _ (fun _ b => b.1) (sq_nonneg _)
  have second : (∑ x, ∑ y, if R x y then u y ^ 2 else 0) ≤
      ∑ y, @ite ℝ (Q y ∧ ¬ P y) (Classical.propDecidable _) (u y ^ 2) 0 := by
    rw [sum_comm]
    exact sum_le_sum fun y _ => single_budget (fun x => R x y)
      (fun _ _ b c => b.2.symm.unique c.2.symm) _ (fun x d => toGap x y d.1 d.2) (sq_nonneg (u y)) (dp := Classical.propDecidable _)
  apply le_trans _ (add_le_add first second)
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases b : P x ∧ Flip f i x y
  · simp [R,b,u]
    linarith [sq_nonneg (a * wave f univ x - wave f univ y)]
  simp [R,b]

theorem bottleneck (f : Policy G B) (p : Local S P) (sub : ∀ x, P x → Q x)
    (last : i ∈ S) (only : ∀ j ∈ S, ∀ x y, P x → Flip f j x y → j = i)
    (toGap : ∀ x y, P x → Flip f i x y → Q y ∧ ¬P y) :
    (1 + price G S ^ 2) * chance f P ≤ chance f Q := by
  have h := price_event f p
  rw [sum_eq_single_of_mem i last (fun j hj n =>
    flux_zero _ _ _ (fun x y a b => n (only j hj x y a b)))] at h
  linarith [flux_bound f sub toGap (price G S),
    mul_le_mul_of_nonneg_left h (price_nonneg G S)]

/-- Keeping all of S active. No orientation or output is prescribed. -/
def lit (S : Finset V) (x : Word G B) : Prop := ∀ i ∈ S, x i ≠ none

omit [DecidableEq V] [Fintype V] [Fintype B] in
theorem lit_local (S : Finset V) : Local S (lit (G := G) (B := B) S) := by
  intro x y h p i k
  rw [← h i k]; exact p i k

omit [Fintype V] [Fintype B] in
theorem Flip.to_blank {x y : Word G B} (b : Flip f i x y) (on : x i ≠ none) :
    y i = none := by
  rcases b with b|b
  · exact (on b.1.1).elim
  exact b.1.1

theorem lit_flux (f : Policy G B) (k : i ∈ S) (a : ℝ) :
    2 * a * flux f (lit S) i ≤
    a^2 * chance f (lit S) + (chance f (lit (S.erase i)) - chance f (lit S)) := by
  apply flux_bound f (fun x h j n => h j (mem_of_mem_erase n))
  intro x y h b
  refine ⟨fun j n => ?_,fun e => e i k (b.to_blank (h i k))⟩
  rw [b.elsewhere (mem_erase.mp n).1]
  exact h j (mem_of_mem_erase n)

end ClockNetwork

import Began

/- **Can there be a time outside as well?** Perhaps the universe as a whole does change, in a time that belongs to nothing in it. This page shows that nobody inside could ever notice. Everybody inside compares things in the universe with each other, for instance the hand of one clock with the hand of another. Such a comparison does not depend on the outside time. Then two descriptions give the same answer to every question that can be asked inside: one with an outside time in which the universe changes, and one with a universe that never changes. So whether there is an outside time is not decided by anything that happens. It is not needed, and it cannot be refuted. -/
namespace Redundant
open scoped InnerProductSpace ComplexConjugate
open OneTime Began

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {κ : Type*} [Fintype κ]

/-- A question that can be asked inside. The outside time makes no difference to it: it can be asked before or after the universe has moved on. -/
def Inside (go : ℝ → V →ₗᵢ[ℂ] V) (X : V →L[ℂ] V) : Prop := ∀ t v, X (go t v) = go t (X v)

/-- The average answer to the question `X` in the state `v`. -/
noncomputable def answer (X : V →L[ℂ] V) (v : V) : ℂ := ⟪v, X v⟫_ℂ

variable {go : ℝ → V →ₗᵢ[ℂ] V}

/-- **Comparing two hands is a question inside.** Both hands turn at the same rate in the outside time. How far one is ahead of the other does not depend on it. -/
theorem hands {a b a' : V →L[ℂ] V} {ω : ℝ} (ha : ∀ t v, a (go t v) = turn (ω * t) • go t (a v)) (hb : ∀ t v, b (go t v) = turn (-(ω * t)) • go t (b v)) (is : a' = b * a) : Inside go a' := fun t v => by
  rw [is, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, ha, map_smul, hb, smul_smul, ← turn_add, neg_add_cancel]
  simp [turn]

/-- **No question inside tells the outside time.** -/
theorem unseen {X : V →L[ℂ] V} (inside : Inside go X) (t : ℝ) (Φ : V) : answer X (go t Φ) = answer X Φ := by
  rw [answer, inside, LinearIsometry.inner_map_map, answer]

/-- A question inside does not connect different energies. -/
theorem parted {X : V →L[ℂ] V} (inside : Inside go X) {x y : V} {e f : ℝ} (hx : ∀ t, go t x = turn (e * t) • x) (hy : ∀ t, go t y = turn (f * t) • y) (h : e ≠ f) : ⟪x, X y⟫_ℂ = 0 :=
  energies hx (fun t => by rw [← inside, hy, map_smul]) h

variable {E : κ → ℝ} {P : κ → V} {Φ : V}

/-- **A universe that never changes gives the same answers.** The state `Φ` may change in the outside time. It is a sum of parts with fixed energies, and none of these parts changes. A universe that is in one of these parts, with the chances `‖P e‖²`, gives the same answer as `Φ` to every question inside, at every outside time. -/
theorem same_answers (h : Parts go E P Φ) {X : V →L[ℂ] V} (inside : Inside go X) (t : ℝ) : answer X (go t Φ) = ∑ e, answer X (P e) := by
  classical
  rw [unseen inside, answer]
  conv_lhs => rw [h.sum]
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [inner_sum, Finset.sum_eq_single e (fun f _ hf => parted inside (h.fixed e) (h.fixed f) (h.differ.ne hf.symm)) (fun g => absurd (Finset.mem_univ e) g), answer]

/-- **Nothing that happens decides about an outside time.** For every universe that changes in an outside time there are universes that do not change at all, with chances that add up to one, so that every question inside has the same answer in both descriptions. -/
theorem undecided (h : Parts go E P Φ) (one : ‖Φ‖ = 1) : (∀ e t, ∃ p : ℂ, ‖p‖ = 1 ∧ go t (P e) = p • P e) ∧ ∑ e, ‖P e‖ ^ 2 = 1 ∧ ∀ X : V →L[ℂ] V, Inside go X → ∀ t, answer X (go t Φ) = ∑ e, answer X (P e) :=
  ⟨fun e t => ⟨_, turn_norm _, h.fixed e t⟩, by rw [← h.square, one, one_pow], fun _ inside t => same_answers h inside t⟩

/-- **To see the outside time one needs something outside.** If the answer to a question does depend on the outside time, then it is not a question inside. -/
theorem outside {X : V →L[ℂ] V} {t : ℝ} (seen : answer X (go t Φ) ≠ answer X Φ) : ¬Inside go X := fun h => seen (unseen h t Φ)

#print axioms hands
#print axioms unseen
#print axioms parted
#print axioms same_answers
#print axioms undecided
#print axioms outside
end Redundant

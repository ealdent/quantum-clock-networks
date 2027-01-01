import Averaged

/- The questions of a clock that acts on the rest contain this action. An observer may use simpler names: "the hand of the clock shows `t` and the rest is in the state `u`". How far do the two ways to call states of
   the rest the same at different readings differ? -/
namespace Weakly
open Carried Lawful Averaged Filter
open scoped InnerProductSpace Topology

variable {J S : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-- A group of maps that keep lengths and depend continuously on the time. -/
structure Group (V : ℝ → J →ₗᵢ[ℂ] J) : Prop where
  none : ∀ x, V 0 x = x
  add : ∀ s t x, V (s + t) x = V s (V t x)
  cont : ∀ x, Continuous fun t => V t x

variable {V V₀ : ℝ → J →ₗᵢ[ℂ] J}

/-- **Two evolutions with a small difference of their energies.** On a state `x` that stays in a set `D` where both have a rate, let the rates differ by at most `b`. Then the evolutions differ by at most `b t`. -/
theorem apart (g : Group V) (g₀ : Group V₀) {D : Set J} {K K₀ : J → J} (hK : ∀ x ∈ D, HasDerivAt (fun t => V t x) (K x) 0) (hK₀ : ∀ x ∈ D, HasDerivAt (fun t => V₀ t x) (K₀ x) 0)
    {x : J} (stays : ∀ t, V₀ t x ∈ D) {b : ℝ} (diff : ∀ t, ‖K₀ (V₀ t x) - K (V₀ t x)‖ ≤ b) {t : ℝ} (t0 : 0 ≤ t) : ‖V t x - V₀ t x‖ ≤ b * t := by
  -- Go forward with the one and back with the other.
  have d : ∀ s, HasDerivAt (fun s => V (-s) (V₀ s x)) (V (-s) (K₀ (V₀ s x) - K (V₀ s x))) s := fun s => by
    have a : HasDerivAt (fun r => V₀ r x) (K₀ (V₀ s x)) s := by
      have h : HasDerivAt (fun r => V₀ r (V₀ s x)) (K₀ (V₀ s x)) (s - s) := by rw [sub_self]; exact hK₀ _ (stays s)
      refine (h.comp_sub_const s s).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
      show V₀ r x = V₀ (r - s) (V₀ s x)
      rw [← g₀.add, sub_add_cancel]
    have c : HasDerivAt (fun r => V (-r) (V₀ s x)) (-(V (-s) (K (V₀ s x)))) s := by
      have h : HasDerivAt (fun r => V r (V₀ s x)) (K (V₀ s x)) (-(s - s)) := by rw [sub_self, neg_zero]; exact hK _ (stays s)
      have i := h.scomp s (((hasDerivAt_id s).sub_const s).neg)
      have j := ((V (-s)).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s i
      have e : (V (-s)).toContinuousLinearMap.restrictScalars ℝ ((-1 : ℝ) • K (V₀ s x)) = -(V (-s) (K (V₀ s x))) := by
        rw [neg_one_smul, map_neg]; rfl
      rw [e] at j
      refine j.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
      show V (-r) (V₀ s x) = V (-s) (V (-(r - s)) (V₀ s x))
      rw [← g.add]; congr 2; ring
    have := product (V := fun r => V (-r)) a c fun z => (g.cont z).comp continuous_neg
    refine this.congr_deriv ?_
    rw [map_sub]; abel
  have m := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => V (-s) (V₀ s x)) (C := b) (fun s _ => (d s).hasDerivWithinAt)
    (fun s _ => by rw [(V (-s)).norm_map]; exact diff s) (Set.left_mem_Icc.mpr t0) (Set.right_mem_Icc.mpr t0)
  simp only [neg_zero, g.none, g₀.none, sub_zero, Real.norm_of_nonneg t0] at m
  have e : ‖V t x - V₀ t x‖ = ‖V (-t) (V₀ t x) - x‖ := by
    rw [← (V t).norm_map (V (-t) (V₀ t x) - x), map_sub, ← g.add, add_neg_cancel, g.none, norm_sub_rev]
  rwa [e]

/-- **The two ways to compare the rest differ little if the interaction is weak.** `V t (c (w (-t) u))` is the state `u` at the reading `t` by the rule that the questions make. `V₀` and `w₀` are the evolutions
    without the interaction, for which this state is "the hand shows `t` and the rest is in the state `u`". If the evolutions differ by at most `b t` each, the names differ by at most `2 b t`. -/
theorem names {c : S →ₗᵢ[ℂ] J} {w w₀ : ℝ → S →ₗᵢ[ℂ] S} {b t : ℝ} {u : S} (inv : ∀ u, w₀ t (w₀ (-t) u) = u) (inv' : ∀ u, w (-t) (w t u) = u) (hV : ‖V t (c (w₀ (-t) u)) - V₀ t (c (w₀ (-t) u))‖ ≤ b * t)
    (hw : ‖w t (w₀ (-t) u) - w₀ t (w₀ (-t) u)‖ ≤ b * t) : ‖V t (c (w (-t) u)) - V₀ t (c (w₀ (-t) u))‖ ≤ 2 * b * t := by
  have a : ‖V t (c (w (-t) u)) - V t (c (w₀ (-t) u))‖ ≤ b * t := by
    rw [← map_sub, ← map_sub, (V t).norm_map, c.norm_map]
    have : w (-t) u - w₀ (-t) u = w (-t) (w₀ t (w₀ (-t) u) - w t (w₀ (-t) u)) := by rw [map_sub, inv, inv']
    rw [this, (w (-t)).norm_map, norm_sub_rev]; exact hw
  calc _ = ‖(V t (c (w (-t) u)) - V t (c (w₀ (-t) u))) + (V t (c (w₀ (-t) u)) - V₀ t (c (w₀ (-t) u)))‖ := by congr 1; abel
    _ ≤ b * t + b * t := (norm_add_le _ _).trans (add_le_add a hV)
    _ = _ := by ring

#print axioms apart
#print axioms names
end Weakly

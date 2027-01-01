import Frequent

/- **How long can a clock run?** A clock that runs exactly evenly for ever needs that the universe has another state that never changes, with another energy. In a box there are many. In endless space, or if the parts of the universe act on each other in a complicated way, there may be none. Then every clock runs only for a while. How long is limited by how long the universe remembers that the hand was used. -/
namespace Endure
open scoped InnerProductSpace ComplexConjugate
open Histories OneTime Accord Frequent ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {U : ℝ → V ≃ₗᵢ[ℂ] V} {E ω : ℝ} {c : V →L[ℂ] V} {Φ : V}

theorem same_energy {E E' : ℝ} (hE : Φ ∈ shell U E) (hE' : Φ ∈ shell U E') (some : Φ ≠ 0) : E = E' := by
  refine neg_injective (turn_same fun t => ?_)
  have a := sub_eq_zero.mpr ((hE t).symm.trans (hE' t))
  rwa [← sub_smul, smul_eq_zero, or_iff_left some, sub_eq_zero] at a

/-- **An exact clock needs a second state that never changes.** If the law turns a hand exactly evenly and does nothing to the state `Φ`, then the hand makes from `Φ` another state that never changes, with another energy. So if all unchanging states have one energy, no exact hand finds anything in them. -/
theorem second (ticks : ∀ t v, c (U t v) = turn (ω * t) • U t (c v)) (runs : ω ≠ 0) (hΦ : Φ ∈ shell U E) (only : ∀ E' : ℝ, ∀ v ∈ shell U E', v ≠ 0 → E' = E) : c Φ = 0 := by
  by_contra h
  have := only _ _ (down ticks hΦ) h
  exact runs (by linarith)

/-- **The universe never forgets that an exact hand was used.** Use the hand on the unchanging state and wait. The overlap of what comes out with what was there at first never gets smaller. -/
theorem never (ticks : ∀ t v, c (U t v) = turn (ω * t) • U t (c v)) (hΦ : Φ ∈ shell U E) (t : ℝ) : ‖⟪c Φ, U t (c Φ)⟫_ℂ‖ = ‖c Φ‖ ^ 2 := by
  rw [down ticks hΦ t, inner_smul_right, norm_mul, turn_norm, one_mul, inner_self_eq_norm_sq_to_K]
  simp

/-- **A clock runs evenly only as long as the universe remembers.** Let the law turn the hand during the time `t` only up to `γ`, and let it leave the state unchanged only up to `ρ`. Then the overlap of the state after the hand was used with the same state at the time `t` is still nearly complete: it is smaller by at most `(γ + ρ) ‖c Φ‖`. So if this overlap is gone after some time, no hand of this kind has run evenly until then. -/
theorem memory {γ ρ t : ℝ} (small : ‖c‖ ≤ 1) (ticks : ‖c (U t Φ) - turn (ω * t) • U t (c Φ)‖ ≤ γ) {p : ℂ} (hp : ‖p‖ = 1) (rest : ‖U t Φ - p • Φ‖ ≤ ρ) : ‖c Φ‖ ^ 2 - (γ + ρ) * ‖c Φ‖ ≤ ‖⟪c Φ, U t (c Φ)⟫_ℂ‖ := by
  have a : ‖p • c Φ - turn (ω * t) • U t (c Φ)‖ ≤ γ + ρ := by
    have e : p • c Φ - turn (ω * t) • U t (c Φ) = (c (U t Φ) - turn (ω * t) • U t (c Φ)) - c (U t Φ - p • Φ) := by rw [map_sub, map_smul]; abel
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ticks ?_)
    refine (c.le_opNorm _).trans ((mul_le_mul_of_nonneg_right small (norm_nonneg _)).trans ?_)
    rw [one_mul]
    exact rest
  have b : ⟪c Φ, p • c Φ⟫_ℂ - turn (ω * t) * ⟪c Φ, U t (c Φ)⟫_ℂ = ⟪c Φ, p • c Φ - turn (ω * t) • U t (c Φ)⟫_ℂ := by rw [inner_sub_right, inner_smul_right (c Φ) (U t (c Φ))]
  have n1 : ‖⟪c Φ, p • c Φ⟫_ℂ‖ = ‖c Φ‖ ^ 2 := by
    rw [inner_smul_right, norm_mul, hp, one_mul, inner_self_eq_norm_sq_to_K]
    simp
  have n2 : ‖turn (ω * t) * ⟪c Φ, U t (c Φ)⟫_ℂ‖ = ‖⟪c Φ, U t (c Φ)⟫_ℂ‖ := by rw [norm_mul, turn_norm, one_mul]
  have := norm_sub_norm_le (⟪c Φ, p • c Φ⟫_ℂ) (turn (ω * t) * ⟪c Φ, U t (c Φ)⟫_ℂ)
  rw [b, n1, n2] at this
  have h := this.trans ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left a (norm_nonneg _)))
  linarith

#print axioms same_energy
#print axioms second
#print axioms never
#print axioms memory
end Endure

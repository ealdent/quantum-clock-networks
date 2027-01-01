import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/- A clock with the energy levels 0, 1, 2, … that is read as sharply as its lowest level permits. The readings `τ` are the usual ones, with the matrix elements `exp (i (n - m) τ)`. They are no states of length one.
   Their mean value with the weight `exp (i τ)` is the operator that raises the level by one, and with the weight `exp (-i τ)` it is the one that lowers it. So a change of description that keeps all
   readings commutes with both. -/
namespace Lowest

variable {F H : Type*} [Field F] [AddCommGroup H] [Module F H] {up down : Module.End F H} {W : Module.End F H}

/-- Raising the level can be undone, but lowering cannot, because there is a lowest level. A state is in the lowest level if `down` takes it to zero. -/
structure Ladder (up down : Module.End F H) : Prop where
  undo : down * up = 1

/-- **A lowest level fixes the history.** The change of description is known at all levels as soon as it is known at the lowest one, and there it acts on the rest of the universe alone. -/
theorem one_map (h : W * up = up * W) (k : W * down = down * W) {q : H} (z : down q = 0) (n : ℕ) : down (W q) = 0 ∧ W ((up ^ n) q) = (up ^ n) (W q) := by
  constructor
  · have := congrArg (fun T : Module.End F H => T q) k
    simp only [Module.End.mul_apply, z, map_zero] at this
    exact this.symm
  · have c : W * up ^ n = up ^ n * W := (show Commute W up from h).pow_right n
    exact congrArg (fun T : Module.End F H => T q) c

/-- Without a lowest level nothing is left of this. If raising can be undone from both sides, every power of `up` is itself a change of description that keeps the readings, and so is every sum of such powers.
    These are the functions of the reading. -/
theorem no_lowest (L : Ladder up down) (both : up * down = 1) (n : ℕ) (s : Module.End F H) (c₁ : Commute s up) (c₂ : Commute s down) : Commute (up ^ n * s) up ∧ Commute (up ^ n * s) down ∧ ∀ q, down q = 0 → q = 0 := by
  have c : Commute up down := by rw [Commute, SemiconjBy, both, L.undo]
  refine ⟨((Commute.refl up).pow_left n).mul_left c₁, (c.pow_left n).mul_left c₂, fun q z => ?_⟩
  have := congrArg (fun T : Module.End F H => T q) both
  simpa [Module.End.mul_apply, z] using this.symm

/-- The energy of the clock, plus a law `s` for the rest that does not touch the clock. In another description it has the same form, and the new law is the old one in another basis, without a number added. -/
theorem law {N s s' : Module.End F H} (inv : ∃ W' : Module.End F H, W' * W = 1 ∧ W * W' = 1) (cN : W * N = N * W) (e : W * (N + s) = (N + s') * W) : ∃ W' : Module.End F H, W' * W = 1 ∧ s' = W * s * W' := by
  obtain ⟨W', a, b⟩ := inv
  refine ⟨W', a, ?_⟩
  have k : W * s = s' * W := by
    have : W * N + W * s = N * W + s' * W := by rw [← mul_add, e, add_mul]
    rwa [cN, add_right_inj] at this
  rw [k, mul_assoc, b, mul_one]

#print axioms one_map
#print axioms no_lowest
#print axioms law
end Lowest

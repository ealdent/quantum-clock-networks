import Frontiers.path_capacity.extensions.DateTranslate

/-! The Bures angle between two auxiliary translates depends only on the time difference. Every uniform partition bounds this angle, even for translates outside the experimental window. -/
namespace DateBit
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead

variable [NeZero d] (C : Clock d)

omit [NeZero d] in
theorem transport (s : ℝ) (X : CMat (Fin d)) :
    (C.propagator s*X) * (C.propagator s*X)ᴴ = evolve C s (X*Xᴴ) := by
  simp only [evolve,conjTranspose_mul,Matrix.mul_assoc]

theorem shorter (s : ℝ) {P N : CMat (Fin d)}
    (p : P.PosSemidef) (n : N.PosSemidef) :
    turn (evolve C s P) (evolve C s N) ≤ turn P N := by
  apply antitone_arccos
  obtain ⟨Y,h,k⟩ := aligned (A := P) n
  have a := overlap_le (C.propagator s * CFC.sqrt P) (C.propagator s * Y)
  have u : (C.propagator s)ᴴ * C.propagator s = 1 :=
    SignalRead.left ⟨_,C.unitary s⟩
  rwa [transport,transport,h,PathMoments.square p,conjTranspose_mul,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ (C.propagator s)ᴴ,u,Matrix.mul_one,k] at a

theorem invariant_turn (s : ℝ) {P N : CMat (Fin d)}
    (p : P.PosSemidef) (n : N.PosSemidef) :
    turn (evolve C s P) (evolve C s N) = turn P N := by
  refine (shorter C s p n).antisymm ?_
  have r := shorter C (-s) (state_pos C s p) (state_pos C s n)
  rwa [evolve_add,evolve_add,neg_add_cancel,evolve_zero,evolve_zero] at r

namespace Orbit
variable {C} (R : Orbit C)

def step (s : ℝ) := turn R.init (evolve C s R.init)

theorem elapsed (x y : ℝ) :
    turn (evolve C x R.init) (evolve C y R.init) = R.step (y-x) := by
  rw [step,← invariant_turn C (-x) (state_pos C x R.ps) (state_pos C y R.ps),
    evolve_add,evolve_add,neg_add_cancel,evolve_zero,sub_eq_neg_add]

theorem cost {L : ℝ} (b : R.path.budget L) (n : ℕ) (x : Interval) :
    let h := (1/2:ℝ)/n
    (n:ℝ) * turn (evolve C (-h) (R.state x)) (evolve C h (R.state x)) ≤ L := by
  intro h
  have m := PathClock.lower R.path R.step (fun x y => R.elapsed x.val y.val) b n
  change (n:ℝ) * turn (evolve C (-h) (evolve C x.val R.init))
    (evolve C h (evolve C x.val R.init)) ≤ L
  rw [evolve_add,evolve_add,R.elapsed,show h+x.val-(-h+x.val)=1/n by unfold h;ring]
  exact m

end Orbit

end
end DateBit

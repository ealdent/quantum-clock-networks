import ModularTime.DelayUniform

noncomputable section
namespace ModularTime.RandomDelay
open Real Set MeasureTheory Filter

variable {V : Type*} [PseudoMetricSpace V]

/-- An isometric action on any pseudometric space. -/
structure Orbit (V : Type*) [PseudoMetricSpace V] where
  move : ℝ → V → V
  cont : ∀ x, Continuous (fun t => move t x)
  zero : ∀ x, move 0 x=x
  act : ∀ s t x, move (s+t) x = move s (move t x)
  iso : ∀ s x y, dist (move s x) (move s y) = dist x y

namespace Orbit
variable (U : Orbit V)

def shift (x : V) (t : ℝ) := dist (U.move t x) x

theorem translated (x : V) (s t : ℝ) :
    dist (U.move (s+t) x) (U.move s x)=U.shift x t := by rw [U.act,U.iso,shift]

theorem motion (x : V) : Displacement (U.shift x) where
  cont := (U.cont x).dist continuous_const
  pos _ := dist_nonneg
  zero := by simp [shift,U.zero]
  even t := by
    rw [← U.translated x t (-t),add_neg_cancel,U.zero,dist_comm,shift]
  add s t := by
    unfold shift
    apply (dist_triangle _ (U.move s x) _).trans
    rw [U.act,U.iso,add_comm]

theorem calibrate (x : V) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    a*dist (U.move t x) x ^2 ≤
       4 * (1+|t|/a)^2 * ∫ u in -a..a, dist (U.move u x) x ^2 :=
  (U.motion x).uniform ha t

end Orbit

end ModularTime.RandomDelay


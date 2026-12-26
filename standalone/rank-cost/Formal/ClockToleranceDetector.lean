import Formal.ClockToleranceGuess

/-!
Apply the randomized decision without requiring the
reference. Positivity and normalization hold on the
entire physical space and every sharp law is respected.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Tolerance
open Readout Resonance Register Offset Universal

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Apparatus
variable (S : Scheme (n d)) (p : Choice d)
def coin (Y : Type) (q : Choice d) : Operator Y :=
  (answerOf S p q:ℂ) • 1
def detector (X Y : Type) :=
  controlled (coin S p Y) X

theorem coin_effect (q : Choice d) : Effect (coin S p Y q) := by
  have e (u : Y → ℂ) : mean (coin S p Y q) u = answerOf S p q * weight u := by
    rw [mean,coin,LinearMap.smul_apply,Module.End.one_apply,Selection.dot_scale_r,dot_self,
      ← Complex.ofReal_mul,Complex.ofReal_re]
  constructor
  · intro u v
    simp only [coin,LinearMap.smul_apply,Module.End.one_apply,
      Selection.dot_scale_r,Selection.dot_scale_l,Complex.conj_ofReal]
  · intro u
    rw [e]
    exact mul_nonneg (answer_nn S p q) (weight_nn u)
  intro u
  rw [e]
  exact mul_le_of_le_one_left (weight_nn u) (answer_le S p q)

theorem effect : Effect (detector S p X Y) := control_effect _ (coin_effect S p)

omit [Fintype X] [Fintype Y] [NeZero d] in
theorem on_input (u : Space d X × Y → ℂ) (t : Space d X × Y) :
    detector S p X Y u t = (answerOf S p t.1.1:ℂ) * u t := rfl

omit [Fintype X] [Fintype Y] in
theorem total : (∑ p, detector S p X Y) = 1 := by
  apply LinearMap.ext
  intro u
  funext t
  rw [LinearMap.sum_apply,sum_apply]
  simp only [on_input,← sum_mul,← Complex.ofReal_sum,payouts,Complex.ofReal_one,one_mul,
    Module.End.one_apply]

variable (L : Model d X Y)
theorem sharp : Sharp L (detector S p X Y) :=
  sharp_control L _ (fun _ => (Commute.one_right _).smul_right _)

end ClockNetwork.Tolerance

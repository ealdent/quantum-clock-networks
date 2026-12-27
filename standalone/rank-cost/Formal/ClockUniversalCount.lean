import Formal.ClockUniversalDecision

/-!
Each pair of source components contributes at most one
unit of success before division by the number of inputs.
Projecting onto a component pair reaches that bound.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Apparatus
variable {I : Type} (d2 : 2 ≤ d) (L : Model d X Y) (α β : I → Source d)
variable (a : ∀ j, weight (α j) = 1) (b : ∀ j, weight (β j) = 1)
variable (r : Y → ℂ) (h : weight r = 1)
variable (M : Choice d → Operator (Space d X × Y))
include d2 a b h in
theorem ceiling (m : admissible L α β M) : success L r M ≤ optimum α β := by
  unfold success optimum
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ ∑ p, ∑ q ∈ classes α β, prob L r M p q := by
      refine sum_le_sum fun p _ => ?_
      rw [← by_group d2 L α β a b r M m p p]
      exact single_le_sum (fun q _ => positive L α β r M m p q) (covers α β p)
    _ = _ := by
      rw [sum_comm]
      simp only [certain L α β r h M m,sum_const,nsmul_eq_mul,mul_one,classes,card_product,
        Nat.cast_mul]

def optimalTest (X Y : Type) (p : Choice d) : Operator (Space d X × Y) :=
  controlled (fun q => yesAt Y p (report α β q)) X

omit [Fintype X] [Fintype Y] [NeZero d] in
theorem in_group (p : Choice d) (u : Space d X × Y → ℂ) (z : Space d X × Y) :
    optimalTest α β X Y p u z = if report α β z.1.1=p then u z else 0 := by
  change yesAt Y p (report α β z.1.1) (fun t => u (z.1,t)) z.2 = _
  rw [yesAt]
  split <;> rfl

include a b in
theorem achievable : admissible L α β (optimalTest α β X Y) := by
  constructor
  · intro p
    let Q : Choice d → Operator Y := fun q => yesAt Y p (report α β q)
    have e : ∀ q, Effect (Q q) := by
      intro q
      unfold Q yesAt
      split
      · exact ⟨fun _ _ => rfl,fun u => by simp [mean,dot_self,weight_nn],
          fun u => by simp [mean,dot_self]⟩
      exact ⟨Witness.zero_sym,fun _ => by simp [mean,dot],
        fun u => by simpa [mean,dot] using weight_nn u⟩
    have g : ∀ q, Commute L.ref (Q q) := by
      intro q
      unfold Q yesAt
      split
      · exact Commute.one_right _
      exact Commute.zero_right _
    refine ⟨control_effect Q e,sharp_control L Q g,fun j => extra L Q _ _ g (a j) (b j) ?_ ?_⟩
    · intro x z u v y
      simp [Q,report,arrange,same_rep α j x z u v]
    intro x z u v y
    simp [Q,report,arrange,same_rep β j x z u v]
  apply LinearMap.ext
  intro u
  funext z
  simp [LinearMap.sum_apply,sum_apply,in_group]

end ClockNetwork.Universal

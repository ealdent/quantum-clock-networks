import Formal.ClockUniversalCount

/-!
Exact maximum for uniform sharp inputs. Extra settings
specify the conservation tests, while the game samples
all ordered sharp pairs with equal probability.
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
include h in
theorem group_probability (p q : Choice d) :
    prob L r (optimalTest α β X Y) p q =
      if report α β q=p then 1 else 0 := by
  rw [prob,mean,optimalTest,control_on_state,dot_product,dot_self,sharp_weight,
    Complex.ofReal_one,one_mul,yesAt]
  split
  · rw [Module.End.one_apply,dot_self,h,Complex.ofReal_re]
  simp [dot]

include h in
theorem reached : success L r (optimalTest α β X Y) = optimum α β := by
  have g : (univ.filter (fun p => report α β p=p)) = classes α β := by
    ext p
    simp only [mem_filter,mem_univ,true_and,representative_pair]
  rw [success,optimum]
  simp only [group_probability L α β r h,← sum_filter,g,sum_const,nsmul_eq_mul,mul_one,
    classes,card_product,Nat.cast_mul]

include d2 a b h in
theorem best :
    IsGreatest {s | ∃ N, admissible L α β N ∧ success L r N=s} (optimum α β) := by
  refine ⟨⟨_,achievable L α β a b,reached L α β r h⟩,?_⟩
  rintro _ ⟨N,m,rfl⟩
  exact ceiling d2 L α β a b r h N m

theorem full_component (j : I) (f : full (α j)) : (components α).card = 1 := by
  have g : components α = {rep α 0} := by
    ext x
    rw [representative,mem_singleton]
    constructor
    · intro w
      exact w.symm.trans (same_rep α j x 0 (f _) (f _))
    rintro rfl
    exact grouping α (rep α) (same_rep α) _
  rw [g,card_singleton]

theorem complete (j : I) (f : full (α j)) (g : full (β j)) :
    optimum α β = 1 / (d:ℝ)^2 := by
  rw [optimum,full_component α j f,full_component β j g,Nat.cast_one,mul_one]

end ClockNetwork.Universal

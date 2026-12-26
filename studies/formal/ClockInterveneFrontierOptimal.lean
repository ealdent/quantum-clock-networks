import Formal.ClockInterveneFrontierHeight

/-! Exact false-positive versus detection frontier. A single product of conserving local projective readouts attains the upper bound for joint binary measurements by changing only the classical scoring of the two labels. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Frontier
open Decision Decision.Internal
open scoped Classical
variable {A B X Y I J : Type}
variable [Fintype X] (G : X → ℝ) (α : ℝ)

theorem attains : (weight (signal X) (test G α)).re = curve G α := by
  rw [← invariant_read (conserving G α),distribution,curve]
  exact congrArg ((Fintype.card X:ℝ)⁻¹ * ·) (sum_congr rfl fun s a => saturation G α a)

theorem readout :
    (∑ z, points G α z * (detector G).output (signal X) z) = curve G α :=
  (expectation _ _ _).symm.trans (attains G α)

variable [Fintype A] [Fintype B] {h : A → ℝ} {k : B → ℝ} {α : ℝ}

theorem guarantee (p : Function.Injective h) (q : Function.Injective k) (n : 0 ≤ α) :
    controls h k α (test (sumLaw h k) α) :=
  safe p q n (physical_test _ _ n).yes (one_shell _ _) (basis_budget _ _ n)

theorem stationary (p : Function.Injective h) (q : Function.Injective k) (n : 0 ≤ α)
    {R : Table (Joint A B)} (s : allowed h k R) :
    (∑ z, points (sumLaw h k) α z * (detector (sumLaw h k)).output R z) ≤ α := by
  rw [← expectation]
  exact guarantee p q n _ s

def achievable (h : A → ℝ) (k : B → ℝ) (α : ℝ) : Set ℝ :=
  {p | ∃ E, Binary E ∧ Invariant (first (sumLaw h k)) E ∧ controls h k α E ∧
    (weight (signal (A × B)) E).re = p}

theorem optimal (p : Function.Injective h) (q : Function.Injective k) (n : 0 ≤ α) :
    IsGreatest (achievable h k α) (curve (sumLaw h k) α) := by
  refine ⟨⟨test _ _,physical_test _ _ n,conserving _ _,guarantee p q n,attains _ _⟩,?_⟩
  rintro t ⟨E,e,b,c,rfl⟩
  exact ceiling e b c

theorem same_apparatus (p : Function.Injective h) (q : Function.Injective k) :
    let F := detector (sumLaw h k)
    ∀ (α : ℝ), 0 ≤ α →
      (∀ R, allowed h k R → (∑ z, points (sumLaw h k) α z * F.output R z) ≤ α) ∧
      IsGreatest (achievable h k α)
        (∑ z, points (sumLaw h k) α z * F.output (signal (A × B)) z) := by
  intro F a u
  exact ⟨fun _ r => stationary p q u r,(readout (sumLaw h k) a).symm ▸ optimal p q u⟩
end Frontier

end ClockNetwork.Intervene.Visibility

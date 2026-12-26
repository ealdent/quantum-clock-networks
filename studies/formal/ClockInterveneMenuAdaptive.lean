import Formal.ClockInterveneMenuCentered

/-! A previous record can choose every operation and the acceptance rule. The stability bound covers any event of the entire adaptive experiment, without multiplying the error by its depth. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Menu
open scoped Classical
variable {A B C D O X : Type}
variable [Fintype X] [Fintype O]

/-- For every binary test conditioned on the next outcome there is a binary
effect on the input. In particular no division by a success probability. -/
def instrument (f : O → Table X → Table X) : Prop :=
  ∀ E : O → Table X, (∀ o, Binary (E o)) →
    ∃ F : Table X, Binary F ∧ ∀ R, (∑ o, weight (f o R) (E o)) = weight R F

/-- The history is newest first. The last effect can also encode a subset of the histories. -/
def run (f : Policy X O) (E : List O → Table X) : ℕ → List O → Table X → ℂ
  | 0, pre, R => weight R (E pre)
  | n+1, pre, R => ∑ o, run f E n (o :: pre) (f pre o R)

theorem reduce {f : Policy X O} {E : List O → Table X}
    (g : ∀ pre, instrument (f pre)) (e : ∀ pre, Binary (E pre)) (n : ℕ) (pre : List O) :
    ∃ F : Table X, Binary F ∧ ∀ R, run f E n pre R = weight R F := by
  induction n generalizing pre with
  | zero => exact ⟨E pre,e pre,fun _ => rfl⟩
  | succ n ih =>
    choose F b h using fun o => ih (o :: pre)
    obtain ⟨T,t,a⟩ := g pre F b
    refine ⟨T,t,fun R => ?_⟩
    rw [run,← a]
    exact sum_congr rfl (fun o _ => h o _)

variable [Fintype A] [Fintype B] {H : A → ℝ} {K : B → ℝ}
variable {R S : Table (A × B)} {f : Policy (A × B) O} {E : List O → Table (A × B)}

theorem same_run (h : localPolicy H K f) (k : ∀ pre, accessible H K (E pre))
    (n : ℕ) (pre : List O) (T : Table (A × B)) :
    run f E n pre (view H K T) = run f E n pre T := by
  induction n generalizing pre T with
  | zero => exact visible_weight (k pre) T
  | succ n ih =>
    rw [run,run]
    refine sum_congr rfl fun o _ => ?_
    have a : f pre o (view H K T) = view H K (f pre o T) :=
      commute h pre [o] T
    rw [a,ih]

theorem adaptive (r : State R) (s : State S) (h : localPolicy H K f)
    (g : ∀ pre, instrument (f pre)) (e : ∀ pre, Binary (E pre))
    (k : ∀ pre, accessible H K (E pre)) (n : ℕ) :
    |(run f E n [] R).re - (run f E n [] S).re| ≤
      Real.sqrt (Fintype.card (A × B) * discrepancy H K R S) := by
  obtain ⟨T,t,a⟩ := reduce g e n []
  rw [← same_run h k n [] R,← same_run h k n [] S,a,a]
  exact (Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt (stability H K r s t))
end Menu

end ClockNetwork.Intervene.Visibility

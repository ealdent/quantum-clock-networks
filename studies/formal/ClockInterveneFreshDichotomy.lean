import Formal.ClockInterveneFreshBatch
import Formal.ClockInterveneAmplify

/-! The calibrated transition criterion is unchanged even when the supplier of a stationary explanation controls the initial joint state of both switches. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Internal
open scoped Classical
variable {A B O : Type} {m : ℕ}
namespace Renew
open Bridge
variable {I J D L : Type}
variable {C : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
variable (J₀ : Laws A B C D) {ρ : Table (A × B)} {τ : Table (C × D)}

def defeats (ρ : Table (A × B)) (τ : Table (C × D)) :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (m n : ℕ) (t : ℝ) (T : Schedule J₀), 1 < m ∧ 0 < n ∧ ceiling m < ε ∧
      let model := predicted J₀ ρ τ t T m n
      let r := tensor (series (Places n) ρ) (series (Places n) τ)
      (∃ R : Table (Question m × Samples A B C D n), State R ∧ right R = r ∧
        1 - ε < pass model (collected J₀ t T n R)) ∧
      ∀ {X : Type} [Fintype X], ∀ (H K : X → ℝ) (S : Table (Question m × X)),
        State S → Invariant (ignoreLabel (fun x => H x + K x)) S →
        ∀ F : Detector X (Fin n → Sheet), pass model (play F H K t S) < ε

theorem exactly_when (s : State ρ) (u : State τ) :
    defeats J₀ ρ τ ↔ J₀.active ρ τ := by
  rw [score_test J₀ s u]
  constructor
  · intro h ε e
    obtain ⟨m,n,t,T,a,b,c,⟨R,_,r,y⟩,_⟩ := h ε e
    letI : NeZero m := ⟨by omega⟩
    rw [honest_law J₀ s u _ _ _ r,included_score] at y
    exact ⟨m,n,t,T,a,b,c,y⟩
  intro h ε e
  obtain ⟨m,n,t,T,a,b,c,y⟩ := h ε e
  letI : NeZero m := ⟨by omega⟩
  have g := tensor_state (series_state (Places n) s) (series_state (Places n) u)
  have x := reduction (fresh m true true (tensor (series (Places n) ρ) (series (Places n) τ)))
  refine ⟨m,n,t,T,a,b,c,⟨_,(prepared_state _ _ g).1,x,?_⟩,?_⟩
  · rw [honest_law J₀ s u _ _ _ x,included_score]
    exact y
  intro X _ H K S p z F
  exact lt_of_le_of_lt (stationary_score F H K t p z _) c

open Collective
theorem any_size (s : State ρ) (u : State τ) :
    shared J₀ ρ τ ↔
      ∃ k : ℕ, 0 < k ∧ defeats (repeatLaw J₀ k) (power k ρ) (power k τ) := by
  rw [activation J₀ s u]
  exact exists_congr fun k => and_congr_right fun _ =>
    (exactly_when _ (power_state s k) (power_state u k)).symm

theorem same_records [NeZero m] (s : State ρ) (u : State τ) (h : ¬ J₀.active ρ τ)
    (t : ℝ) (T : Schedule J₀) (n : ℕ) {R : Table (Question m × Samples A B C D n)}
    (p : right R = tensor (series (Places n) ρ) (series (Places n) τ)) :
    collected J₀ t T n R =
      collected J₀ t T n (prepare m true true
        (tensor (series (Places n) (cut J₀.clocks ρ)) (series (Places n) (cut J₀.meters τ)))) := by
  rw [honest_law J₀ s u _ _ _ p,
    honest_law J₀ (cut_state _ s) (cut_state _ u) _ _ _ (reduction (fresh _ _ _ _)),
    simulated J₀ h]
end Renew
end Internal
end Decision

end ClockNetwork.Intervene.Visibility

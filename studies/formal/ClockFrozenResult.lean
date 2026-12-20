import Formal.ClockFrozenExtremes

/-!
The known-source optimum stays strictly below one for
every finite clock and every delay. Both endpoint
populations give explicit losses, uniform in the delay.
Every competitor encounters the loss arbitrarily late.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Frozen
open Readout Resonance Register Offset Apparatus Grouped

open Epoch BinarySign ExchangeRead EnergyShell BinaryStates Selection Witness Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}
open scoped ComplexOrder
variable {T : Operator Z} {D : Z → Prop} {v : Mat (Z × Z)}

variable {a b : ℝ}

theorem bound (h : State ρ) (r : ExchangeRead.Stationary H ρ)
    (u : Lowest F ρ a) (v : Highest F ρ b) (w : a < b) (s : ℝ) :
    result F h s ≤ 1 - (level F ρ a ^ 2 + level F ρ b ^ 2)/2 := by
  rw [← both h u v w]
  apply ceiling h r
  intro i j p q e
  rcases e with e|e
  · linarith [u i p,u j q]
  linarith [v i p,v j q]

theorem floor (h : State ρ) (r : ExchangeRead.Stationary H ρ) (F : Z → ℝ) :
    ∃ δ > (0:ℝ), ∀ s, result F h s ≤ 1-δ := by
  obtain ⟨l,u,g⟩ := lowest h F
  refine ⟨level F ρ l ^ 2 / 2,by positivity,fun s => ?_⟩
  rw [← bottom h l u]
  apply ceiling h r
  intro i j p q e
  linarith [u i p,u j q]

theorem no_perfect (h : State ρ) (F : Z → ℝ) :
    ∃ δ > (0:ℝ), ∀ s c, ∀ M : Operator (Z × Z), Effect M → ∃ t ≥ c,
      ExchangeRead.fair M F ρ t s ≤ 1-δ ∧ ∃ f, win M F ρ t s f ≤ 1-δ := by
  have a : ExchangeRead.Stationary (fun _ => 0) ρ := fun _ _ _ => rfl
  obtain ⟨δ,v,p⟩ := floor h a F
  refine ⟨δ,v,fun s c M g => ?_⟩
  obtain ⟨t,b,k,f,w⟩ := Epoch.ceiling h F s c g
  exact ⟨t,b,k.trans (p s),f,w.trans (p s)⟩

end ClockNetwork.Frozen

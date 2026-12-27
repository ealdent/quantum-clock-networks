import Formal.ClockEpochReader

/-!
Solve the two-copy decision for an arbitrary finite
stationary mixed input with known density matrix but
unknown real origin. The upper bound allows unrestricted
effects and holds beyond every lower time cutoff.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Epoch
open Readout Resonance Register Offset Apparatus Grouped

open BinarySign ExchangeRead EnergyShell BinaryStates Selection Witness Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}

theorem ceiling (h : State ρ) (F : Z → ℝ) (s c : ℝ) (g : Effect M) :
    ∃ t ≥ c, ExchangeRead.fair M F ρ t s ≤ result F h s ∧
      ∃ f, win M F ρ t s f ≤ result F h s := by
  obtain ⟨t,a,b⟩ := (optimal (gather F) (symmetric_delta F h s) c).2.2.2 M g
  have e : ExchangeRead.fair M F ρ t s ≤ result F h s := by
    rw [value_diff,result]
    linarith
  obtain ⟨f,u⟩ := some_sign M F ρ t s
  exact ⟨t,a,e,f,u.trans e⟩

theorem minimax (h : State ρ) (a : ExchangeRead.Stationary H ρ) (F : Z → ℝ) (s c : ℝ) :
    let p := result F h s
    let T := detector F h s
    (Effect T ∧ Admissible H F T ∧ ∀ t f, win T F ρ t s f = p) ∧
    ∀ M : Operator (Z × Z), Effect M → ∃ t ≥ c,
      ExchangeRead.fair M F ρ t s ≤ p ∧ ∃ f, win M F ρ t s f ≤ p :=
  ⟨⟨(legal h a F s).1,(legal h a F s).2,wins h F s⟩,fun _ => ceiling h F s c⟩

theorem exchange_le (h : State ρ) (a : ExchangeRead.Stationary H ρ) (F : Z → ℝ) (s : ℝ) :
    (1+contrast F ρ s)/2 ≤ result F h s := by
  obtain ⟨t,_,_,f,p⟩ := ceiling h F s 0 (ExchangeRead.valid H F s)
  rwa [ExchangeRead.success h a] at p

theorem collapse (h : State ρ) (a : ExchangeRead.Stationary H ρ)
    (g : Separated F ρ) (s : ℝ) :
    result F h s = (1+contrast F ρ s)/2 := by
  obtain ⟨t,_,_,f,p⟩ := (sidon h a g s 0).2 _ (legal h a F s).1
  rw [wins] at p
  exact le_antisymm p (exchange_le h a F s)

end ClockNetwork.Epoch

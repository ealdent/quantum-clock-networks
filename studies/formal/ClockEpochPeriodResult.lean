import Formal.ClockEpochPeriodLadder

/-!
For two inputs an exactly known period suffices to impose the global unknown-origin optimum, even for unrestricted competitors.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EpochPeriod
open Readout Resonance Register Offset Apparatus Grouped

open Real BandClock BandDetune ExchangeRead BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s c : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {d r D m n : ℕ} {A B : Fin d → ℝ} {η : ℝ}
variable {i j : Z} {M : Operator (Z × Z)}


theorem minimax (p : 0 < D) (u : 0 < m) (g : Grid (Epoch.gather F) D m)
    (h : State ρ) (a : ExchangeRead.Stationary H ρ) (s c : ℝ) :
    let w := Epoch.result F h s
    let T := Epoch.detector F h s
    (Effect T ∧ Epoch.Admissible H F T ∧ ∀ t f, win T F ρ t s f = w) ∧
    ∀ M : Operator (Z × Z), Effect M →
      (∑ k : Fin m, ExchangeRead.fair M F ρ (epoch D k+c) s ≤ (m:ℝ)*w) ∧
      ∃ k : Fin m, epoch D k+c ∈ Set.Ico c (c+length D) ∧
        ExchangeRead.fair M F ρ (epoch D k+c) s ≤ w ∧
        ∃ f, win M F ρ (epoch D k+c) s f ≤ w := by
  haveI : Nonempty (Fin m) := ⟨⟨0,u⟩⟩
  have z := remove p g c
  refine ⟨(Epoch.minimax h a F s c).1,fun M b => ?_⟩
  obtain ⟨k,e⟩ := one z h s b
  exact ⟨by simpa only [Fintype.card_fin] using score z h s b,k,inside p c k,e⟩

theorem interval (a : Ladder A B η) (p : 0 < D) (b : FiniteLadder.OnGrid A D)
    {ρ : Mat (Fin d × X)} (h : State ρ) (s c : ℝ)
    {M : Operator ((Fin d × X) × (Fin d × X))} (q : Effect M) :
    let F := ExchangeRead.localFreq (Y:=X) A
    let w := Epoch.result F h s
    ∃ t ∈ Set.Ico c (c+length D), ExchangeRead.fair M F ρ t s ≤ w ∧
      ∃ f, win M F ρ t s f ≤ w := by
  haveI : Nonempty (Fin (count d D)) := ⟨⟨0,Nat.succ_pos _⟩⟩
  obtain ⟨k,e⟩ := one (ladder a p b c) h s q
  exact ⟨_,inside p c k,e⟩

end ClockNetwork.EpochPeriod

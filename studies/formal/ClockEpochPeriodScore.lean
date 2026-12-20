import Formal.ClockEpochPeriodAverage

/-!
The same finite menu bounds the fair sign score for every effect and every delay. It is chosen before either is known.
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


theorem score {u : J → ℝ} (v : Epoch.Removes (Epoch.gather F) u)
    (h : State ρ) (s : ℝ) (a : Effect M) :
    ∑ k, ExchangeRead.fair M F ρ (u k) s ≤ (Fintype.card J:ℝ)*Epoch.result F h s := by
  have b := best_bound v (Epoch.symmetric_delta F h s) a
  simp only [Epoch.value_diff,← sum_div,sum_add_distrib,sum_const,card_univ,
    nsmul_eq_mul,mul_one,Epoch.result]
  linarith

theorem one [Nonempty J] {u : J → ℝ} (v : Epoch.Removes (Epoch.gather F) u)
    (h : State ρ) (s : ℝ) (a : Effect M) :
    ∃ k, ExchangeRead.fair M F ρ (u k) s ≤ Epoch.result F h s ∧
      ∃ f, win M F ρ (u k) s f ≤ Epoch.result F h s := by
  obtain ⟨k,t⟩ := some_le (g:=fun k => ExchangeRead.fair M F ρ (u k) s) (score v h s a)
  obtain ⟨f,b⟩ := some_sign M F ρ (u k) s
  exact ⟨k,t,f,b.trans t⟩

end ClockNetwork.EpochPeriod

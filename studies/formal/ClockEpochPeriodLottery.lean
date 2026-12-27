import Formal.ClockEpochPeriodResult

/-!
Choose a classical ticket independently of the unknown origin and direction. Random waits, delays and effects share one adverse date.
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


variable {w : J → ℝ} {T : J → Operator (Z × Z)}

def trade (h : State ρ) (F : Z → ℝ) (w s : J → ℝ) :=
  ∑ j, w j * Epoch.result F h (s j)

def both (w : J → ℝ) (T : J → Operator (Z × Z)) (F : Z → ℝ) (ρ : Mat Z)
    (u s : J → ℝ) (t : ℝ) :=
  ∑ j, w j * ExchangeRead.fair (T j) F ρ (t + u j) (s j)

theorem mixed (g : Grid (Epoch.gather F) D m) (p : 0 < D) (h : State ρ)
    (a : ∀ j, Effect (T j)) (r : ∀ j, 0 ≤ w j) (u s : J → ℝ) (c : ℝ) :
    ∑ k : Fin m, both w T F ρ u s (epoch D k+c) ≤ (m:ℝ)*trade h F w s := by
  unfold both trade
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro j _
  rw [← mul_sum,mul_left_comm _ (w j)]
  apply mul_le_mul_of_nonneg_left _ (r j)
  simpa only [Fintype.card_fin,add_assoc] using score (remove p g (c+u j)) h (s j) (a j)

theorem outcome (w : J → ℝ) (T : J → Operator (Z × Z)) (F : Z → ℝ)
    (ρ : Mat Z) (u s : J → ℝ) (t : ℝ) :
    ∃ f, ExchangeRead.chance w T F ρ (fun j => t+u j) s f ≤ both w T F ρ u s t := by
  by_contra! h
  have e : both w T F ρ u s t = (ExchangeRead.chance w T F ρ (fun j => t+u j) s true +
      ExchangeRead.chance w T F ρ (fun j => t+u j) s false)/2 := by
    simp only [both,ExchangeRead.chance,ExchangeRead.fair,← mul_div_assoc,← sum_div,mul_add,sum_add_distrib]
  linarith only [e,h true,h false]

theorem lottery (g : Grid (Epoch.gather F) D m) (p : 0 < D) (q : 0 < m)
    (h : State ρ) (a : ∀ j, Effect (T j)) (r : ∀ j, 0 ≤ w j) (u s : J → ℝ) (c : ℝ) :
    ∃ t ∈ Set.Ico c (c + length D),
      both w T F ρ u s t ≤ trade h F w s ∧
      ∃ f, ExchangeRead.chance w T F ρ (fun j => t+u j) s f ≤ trade h F w s := by
  haveI : Nonempty (Fin m) := ⟨⟨0,q⟩⟩
  obtain ⟨k,e⟩ := some_le (g:=fun k : Fin m => both w T F ρ u s (epoch D k+c))
    (by rw [Fintype.card_fin]; exact mixed g p h a r u s c)
  obtain ⟨f,b⟩ := outcome w T F ρ u s (epoch D k+c)
  exact ⟨_,inside p c k,e,f,b.trans e⟩

theorem attain (h : State ρ) (a : ExchangeRead.Stationary H ρ)
    (F : Z → ℝ) (w u s : J → ℝ) :
    ∃ T : J → Operator (Z × Z), (∀ j, Effect (T j) ∧ Epoch.Admissible H F (T j)) ∧
      ∀ t f, ExchangeRead.chance w T F ρ (fun j => t+u j) s f = trade h F w s :=
  ⟨fun j => Epoch.detector F h (s j),fun _ => Epoch.legal h a F _,
    fun _ _ => by simp only [ExchangeRead.chance,trade,Epoch.wins]⟩

end ClockNetwork.EpochPeriod

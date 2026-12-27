import Formal.ClockBand48Duration

/-!
One fixed calibrated experiment. Give a bound for each sign, a guaranteed duration and a universal comparison over a full period.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Band48
open Readout Resonance Register Offset Apparatus Grouped

open Real BandClock BandRead BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate
variable {a b c x u v : ℝ} {d r D : ℕ} {k l : Fin r} {z : ℂ}
open QuadraticLadder (radius Freq H bound)
open Horizon (angle margin report detect)
variable {t δ : ℝ}


theorem example48 (h : |t| ≤ 10) (f : Bool) :
    let F := Freq 48 552000
    let ρ := band 48 3
    let V := BandFilter.reader 48 3
    let Q := Abstain.answer V F ρ t BandFilter.delay
    0.7306246 ≤ Q f f ∧ Q (!f) f ≤ 0.000116325 ∧
    0.8652541375 ≤ ExchangeRead.chance (fun _ => 1/2) (ticket V) F ρ
        (fun _ => t) (fun _ => BandFilter.delay) f := by
  obtain ⟨a,b⟩ := measured (by decide) short h f
  exact ⟨a,b,forced (by decide) short h f⟩

theorem window :
    Horizon.limit 48 3 552000 ∈ Set.Icc 322.4 (552000*π) := by
  have e := (duration (show 1342 ≤ 552000 by decide)).2.1
  have a : 322.4 ≤ reach 552000 := by
    unfold reach
    push_cast
    linarith only [pi_lt_d4]
  exact ⟨a.trans e.1,e.2.trans_eq (by push_cast;ring)⟩

theorem lottery {J : Type} [Fintype J] (s v w : J → ℝ)
    (a : ∀ j, 0 ≤ w j) (b : ∑ j, w j = 1) (c : ℝ)
    (T : J → Operator (Site 48 × Site 48)) (e : ∀ j, Effect (T j)) :
    let F := Freq 48 552000
    ∃ t ∈ Set.Ico c (c+1104000*π),
      EpochPeriod.both w T F (band 48 3) v s t ≤ 21/32 ∧
      ∃ f, ExchangeRead.chance w T F (band 48 3) (fun j => t+v j) s f ≤ 21/32 := by
  have u : 2*QuadraticLadder.radius 48 < 552000 := by rw [constants.1];norm_num
  have m : EpochPeriod.length 552000 = 1104000*π := by
    rw [EpochPeriod.length];push_cast;ring
  have k : (1+QuadraticLadder.bound 48 3)/2 = 21/32 := by rw [constants.2];norm_num
  simpa only [m,k] using QuadraticLadder.lottery u (by decide : 0 < 3)
    (by decide) s v w a b c T e

end ClockNetwork.Band48

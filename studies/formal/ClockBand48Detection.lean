import Formal.ClockBand48Coin

/-!
At the stated small angle, bound the probabilities of both labels separately, then resolve silence without bias.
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


theorem measured {τ : ℝ} (p : 0 < D) (g : angle 48 D τ ∈ Set.Icc (0:ℝ) 0.0107854)
    (h : |t| ≤ τ) (f : Bool) :
    let Q := Abstain.answer (BandFilter.reader 48 3) (Freq 48 D) (band 48 3) t BandFilter.delay
    0.7306246 ≤ Q f f ∧ Q (!f) f ≤ 0.000116325 := by
  have a : angle 48 D τ ∈ Set.Icc (0:ℝ) (π/2) :=
    ⟨g.1,g.2.trans (by linarith only [pi_gt_three])⟩
  have b := Horizon.early (by decide : 0 < 3) (by decide) p a h f
  exact ⟨(close g).1.trans b.1,b.2.2.2.trans (close g).2⟩

theorem physical (u : 2*QuadraticLadder.radius 48 < D) :
    let V := BandFilter.reader 48 3
    State (band 48 3) ∧ ExchangeRead.Stationary (H 48 D) (band 48 3) ∧
    Reservoir.POVM (Abstain.record V) ∧
    ∀ f, Effect (ticket V f) ∧ Horizon.Conserves (ticket V f) (H 48 D) := by
  obtain ⟨a,b,h,w⟩ := Horizon.physical (by decide : 0 < 3) (by decide) u
  exact ⟨a,b,h,fun f => ⟨valid h f,conserved (fun o => (w o).1) f,conserved (fun o => (w o).2) f⟩⟩

theorem forced {τ : ℝ} (p : 0 < D) (g : angle 48 D τ ∈ Set.Icc (0:ℝ) 0.0107854)
    (h : |t| ≤ τ) (f : Bool) :
    0.8652541375 ≤ ExchangeRead.chance (fun _ => 1/2) (ticket (BandFilter.reader 48 3))
      (Freq 48 D) (band 48 3) (fun _ => t) (fun _ => BandFilter.delay) f := by
  rw [assigned (BandClock.source (by decide) (by decide))]
  obtain ⟨a,b⟩ := measured p g h f
  linarith only [a,b]

end ClockNetwork.Band48

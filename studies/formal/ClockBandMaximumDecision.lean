import Formal.ClockBandMaximumRegular

/-!
At delay π/m the regular Fourier band attains the optimal worst-case probability for either sign, even against finite lotteries with unrestricted binary effects.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandMaximum
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open BandClock (Site node atom band localClock)
open ToneRead (spin)
open ExchangeRead (angle shifted contrast)
open ExchangeLimit (Grid Separated)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {I : Type} [Fintype I] {d r m n : ℕ} {s t : ℝ}
variable {i j : Fin d} {x y : Site d} {F H : Site d → ℝ}


theorem robust (p : 0 < r) (q : 0 < m) (h : d = r*m) :
    let H := BandClock.total d
    let F := localClock d
    let R := ExchangeRead.reader H F (π/m)
    Effect R ∧ ExchangeRead.Legal H R ∧
      ∀ z, UnitPhases z → ∀ t f, ExchangeRead.win R F (rotate z (band d r)) t (π/m) f =
        rate r m := by
  refine ⟨ExchangeRead.valid ..,ExchangeRead.laws ..,fun z u t f => ?_⟩
  rw [ExchangeRead.same_win (BandClock.source p (threshold p q h).1)
    (BandClock.stationary d r) _ _ _ _ u,attains p q h,rate]

theorem randomized (p : 0 < r) (q : 0 < m) (h : d = r*m)
    {w : I → ℝ} (e : ∀ i, 0 ≤ w i) (k : ∑ i, w i = 1) (F : Site d → ℝ) (v s : I → ℝ)
    {T : I → Operator (Site d × Site d)} (g : ∀ i, Effect (T i)) :
    ∃ z, UnitPhases z ∧
      (ExchangeRead.chance w T F (rotate z (band d r)) v s true +
        ExchangeRead.chance w T F (rotate z (band d r)) v s false)/2 ≤ rate r m ∧
      ∃ f, ExchangeRead.chance w T F (rotate z (band d r)) v s f ≤ rate r m := by
  obtain ⟨a,b⟩ := threshold p q h
  rw [← ceiling p q h]
  exact ExchangeLimit.lottery (BandClock.source p a) q b.le e k F v s g

theorem limit (p : 0 < r) :
    Filter.Tendsto (rate r) Filter.atTop (nhds (1/2+1/((r:ℝ)*π))) := by
  have k := (PhaseCircle.limit.div_const (r:ℝ)).const_add 1
  convert k.div_const 2 using 2
  field_simp

end ClockNetwork.BandMaximum

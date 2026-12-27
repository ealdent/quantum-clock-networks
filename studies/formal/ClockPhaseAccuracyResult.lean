import Formal.ClockPhaseAccuracyBand

/-!
One family combines an unbounded minimum under the zero
error condition and asymptotically reliable approximate
readout using only two preparations. The perturbations
may depend on the requested finite time horizon.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseAccuracy
open Readout Resonance Register Offset Apparatus Grouped

open Real BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {m l : Fin r}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}


theorem simultaneous (p : 0 < r) (u : 0 < η) (a : 0 ≤ τ) :
    let d := BandRead.lengthFor r
    let R := BandFilter.reader d r
    ∃ A B : Fin d → ℝ, Ladder A B η ∧
      ExactCost (localClock d) (band d r) 2 ∧
      ExactCost (ExchangeRead.localFreq A) (band d r) (r+1) ∧
      Reservoir.POVM (Abstain.record R) ∧
      ∀ t, |t| ≤ τ → ∀ f,
        let Q := Abstain.answer R (ExchangeRead.localFreq A) (band d r) t BandFilter.delay
        1-2/(r:ℝ) < Q f f ∧ Q (!f) f ≤ (1/(r:ℝ))^2 := by
  have x : (1:ℝ) ≤ r := by exact_mod_cast p
  have z : 1/(r:ℝ) ∈ Set.Ioc 0 (π/2) :=
    ⟨by positivity,(one_div_le_one_div_of_le one_pos x).trans
      (by linarith only [Real.pi_gt_three])⟩
  have l := BandRead.large p
  obtain ⟨A,B,δ,y,b,k,g,c,v⟩ := compatible p l u a z
  refine ⟨A,B,y,g,c,BandFilter.measurement p l,fun t w f => ?_⟩
  have e := risk v w f
  refine ⟨?_,e.2.trans (pow_le_pow_left₀ b.le k _)⟩
  exact lt_of_lt_of_le (by
    rw [show 2/(r:ℝ) = 1/r+1/(r:ℝ) by ring]
    linarith only [BandRead.growing p,k]) e.1

theorem finite_time (p : 0 < r) (h : 4*r ≤ d) (y : Ladder A B ε)
    (k : ε * budget τ ∈ Set.Icc 0 (π/2)) (w : |t| ≤ τ) (f : Bool) :
    let δ := ε * budget τ
    let Q := Abstain.answer (BandFilter.reader d r) (ExchangeRead.localFreq A)
      (band d r) t BandFilter.delay
    floorRate δ (BandRead.rate d r) ≤ Q f f ∧ Q (!f) f ≤ sin δ ^ 2 :=
  let e := intervals (safe y p h k) w f
  ⟨e.1.1,e.2⟩

end ClockNetwork.PhaseAccuracy

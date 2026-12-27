import Formal.ClockHorizonResult

/-!
A single theorem for any desired calibration length and maximum detuning. The very same Hamiltonians enforce the long-time upper bound even against unconstrained competitors.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Horizon
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}

open GridRadius (Best Hidden Fits Ends Feasible)
open CompactGrid (Supports Least)
open TwoRead (Weak)
variable {v : Fin d → ℤ} {R D : ℕ}

open Real
open GridRadius (code)
open FiniteLadder (OnGrid)
variable {τ ε : ℝ}

open QuadraticLadder (radius bow Freq H size bound flag)
open PhaseAccuracy (Safe budget)
variable {θ : ℝ}


theorem comparison (p : 4 ≤ r) (a : 0 < η) (τ : ℝ) :
    let d := BandRead.lengthFor r
    ∃ D : ℕ, let F := Freq d D
             let ρ := band d r
             let M := report d r
             Ladder (QuadraticLadder.left d D) (QuadraticLadder.right d D) η ∧
             State ρ ∧ ExchangeRead.Stationary (H d D) ρ ∧
             Effect M ∧ Conserves M (H d D) ∧
             ¬Commute (Epoch.law (Epoch.gather F)) (mat M) ∧
             (∀ t, |t| ≤ τ → ∀ f,
               1-2/(r:ℝ) < ExchangeRead.win M F ρ t BandFilter.delay f) ∧
             (∀ s c : ℝ, ∀ T : Operator (Site d × Site d), Effect T →
               ∃ t ∈ Set.Ico c (c+EpochPeriod.length D), ∃ f,
                 ExchangeRead.win T F ρ t s f ≤ (1+1/(r:ℝ))/2) := by
  have h : 0 < r := by omega
  have q := BandRead.large h
  obtain ⟨D,u,v,k,_⟩ := detuned p a τ
  have w := narrow h u
  have l := physical h q w
  have e := (family p u).2.2
  refine ⟨D,(QuadraticLadder.package (by omega) w v).1,l.1,l.2.1,
    proper h q,e.1,e.2,fun t j f => ?_,fun s c T z => ?_⟩
  · have y := j.trans k.le
    cases f
    · have m := (signals h u y false).2
      have n : 0 < (1:ℝ)/r := by positivity
      have x : 1/(r:ℝ) ≤ 1 := (div_le_iff₀ (by positivity)).mpr
        (by rw [one_mul]; exact_mod_cast h)
      change 1-2/(r:ℝ) < 1-detect (BandRead.lengthFor r) r D t false
      change detect _ _ _ _ _ ≤ _ at m
      rw [show 2/(r:ℝ) = 1/r+1/(r:ℝ) by ring]
      nlinarith
    exact (signals h u y true).1
  obtain ⟨t,j,_,f,g⟩ := QuadraticLadder.ceiling w h (by omega) s c z
  refine ⟨t,j,f,g.trans ?_⟩
  rw [QuadraticLadder.bound]
  linarith only [show (0:ℝ) ≤ 1/BandRead.lengthFor r by positivity]

end ClockNetwork.Horizon

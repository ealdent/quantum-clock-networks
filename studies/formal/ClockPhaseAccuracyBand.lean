import Formal.ClockPhaseAccuracyRead

/-!
For any positive tolerance and any finite observation
horizon, choose a detuning for which the exact cost jumps
but the old conserving reader has very low error at all
origins within the horizon.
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


def budget (τ : ℝ) := 2*τ+π/2

theorem safe (y : Ladder A B ε) (p : 0 < r) (h : 4*r ≤ d)
    (b : ε * budget τ ∈ Set.Icc 0 (π/2)) :
    Safe (BandFilter.reader d r) (ExchangeRead.localFreq A) (band d r) τ
      BandFilter.delay (BandRead.rate d r) (ε * budget τ) := by
  have g : ∀ i : Site d, |ExchangeRead.localFreq A i - localClock d i| ≤ ε :=
    fun i => (y.near i.1).1.le
  have q : exposure 0 ε τ BandFilter.delay = ε * budget τ := by
    rw [exposure,mul_zero,zero_add,BandFilter.delay,abs_of_pos (by positivity),budget]
  have c := readout (source p (by omega)) (BandRead.time_only p h) g
    (show ∀ i, |(0:Site d → ℝ) i| ≤ 0 by simp) (τ:=τ) (q.symm ▸ b)
  rwa [none,q] at c

theorem relax (y : Ladder A B ε) (u : ε ≤ η) : Ladder A B η :=
  {y with near := fun i => ⟨(y.near i).1.trans_le u,(y.near i).2.trans_le u⟩}

theorem compatible (p : 0 < r) (h : 4*r ≤ d) (u : 0 < η)
    (a : 0 ≤ τ) (k : θ ∈ Set.Ioc 0 (π/2)) :
    ∃ (A B : Fin d → ℝ) (δ : ℝ), Ladder A B η ∧ 0 < δ ∧ δ ≤ θ ∧
      ExactCost (localClock d) (band d r) 2 ∧
      ExactCost (ExchangeRead.localFreq A) (band d r) (r+1) ∧
      Safe (BandFilter.reader d r) (ExchangeRead.localFreq A) (band d r) τ
        BandFilter.delay (BandRead.rate d r) δ := by
  have g : 0 < budget τ := by unfold budget;positivity
  let ε := min η (θ/budget τ)
  have t : 0 < ε := lt_min u (div_pos k.1 g)
  have b : ε * budget τ ≤ θ := (le_div_iff₀ g).mp (min_le_right ..)
  obtain ⟨A,B,y,c⟩ := ladders (d:=d) (by omega) t
  have q := mul_pos t g
  exact ⟨A,B,_,relax y (min_le_left ..),q,b,regular p h,changed y (c r) p (by omega),
    safe y p h ⟨q.le,b.trans k.2⟩⟩

end ClockNetwork.PhaseAccuracy

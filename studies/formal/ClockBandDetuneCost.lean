import Formal.ClockBandDetuneStationary

/-!
When the requested drift is local time itself, the
minimum holds for a known nontrivial starting interval,
for an arbitrary origin, and even for one lucky report
with zero false reports throughout that interval.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandDetune
open Readout Resonance Register Offset Apparatus Grouped

open PhaseDrift BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {m l : Fin r}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}


def Origins (F : Z → ℝ) (s t : ℝ) (e : Z → ℂ) :=
  ∃ v ∈ Set.Ico s t, e = ExchangeRead.phase F v

def Unknown (F : Z → ℝ) (e : Z → ℂ) := ∃ v, e = ExchangeRead.phase F v

omit [Fintype Z] in
theorem inside (s t : ℝ) (F : Z → ℝ) (e : Z → ℂ)
    (h : Segment F (ExchangeRead.phase F s) (t-s) e) : Origins F s t e := by
  obtain ⟨v,⟨a,b⟩,rfl⟩ := h
  refine ⟨s+v,⟨by linarith,by linarith⟩,?_⟩
  funext i
  simp only [Batch.start,Pi.mul_apply,ExchangeRead.phase,mul_add,ToneRead.add]

theorem interval (y : Ladder A B δ) (c : Resolves (ExchangeRead.localFreq A) (band d r))
    (p : 0 < r) (h : r < d) (b : s < t) (n : ℕ) :
    let L : Site d → ℝ := ExchangeRead.localFreq A
    Possible (Origins L s t) L (band d r) n ↔ r+1 ≤ n := by
  let L : Site d → ℝ := ExchangeRead.localFreq A
  have g := source p h.le
  have u := stationary y r
  have a : Function.Injective (fun i => L (i,i)) := y.first.injective
  refine (PhaseDrift.classification g u (Epoch.unit L s) c (sub_pos.mpr b) ?_
    (inside s t L)).trans ((OrbitRead.classification g u).trans (threshold a p h n))
  rintro _ ⟨v,_,rfl⟩
  exact Epoch.unit L v

theorem all_times (y : Ladder A B δ) (c : Resolves (ExchangeRead.localFreq A) (band d r))
    (p : 0 < r) (h : r < d) (n : ℕ) :
    let L : Site d → ℝ := ExchangeRead.localFreq A
    Possible (Unknown L) L (band d r) n ↔ r+1 ≤ n := by
  let L : Site d → ℝ := ExchangeRead.localFreq A
  have g := source p h.le
  have u := stationary y r
  have a : Function.Injective (fun i => L (i,i)) := y.first.injective
  refine (PhaseDrift.classification g u (Epoch.unit L 0) c (sub_pos.mpr one_pos) ?_
    ?_).trans ((OrbitRead.classification g u).trans (threshold a p h n))
  · rintro _ ⟨v,rfl⟩
    exact Epoch.unit L v
  intro e k
  obtain ⟨t,_,w⟩ := inside 0 1 L e k
  exact ⟨t,w⟩

theorem achieve (y : Ladder A B δ) (p : 0 < r) (h : r < d) (n : ℕ) :
    Achievable (EnergyShell.energy A B) (ExchangeRead.localFreq A) (band d r) n ↔
      r+1 ≤ n :=
  (OrbitRead.classification (source p h.le) (stationary y r)).trans
    (threshold y.first.injective p h n)

end ClockNetwork.BandDetune

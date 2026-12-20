import Formal.ClockFiniteLadderSpectrum
import Formal.ClockPhaseAccuracyBand

/-!
The exact discontinuity survives on common rational
energy grids for every prescribed displacement tolerance.
The same grid can be used for every rank below the radix.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiniteLadder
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


open Real

theorem explicit (u : 2 ≤ d) (p : 0 < K) (g : 1 < b) :
    let D := denominator d b K
    0 < D ∧ ∃ A B : Fin d → ℝ, Ladder A B (2/(K:ℝ)) ∧ OnGrid A D ∧ OnGrid B D ∧
      ∀ r, 0 < r → r < b → r < d →
        ExactCost (ExchangeRead.localFreq A) (band d r) (r+1) := by
  let o : Fin d := ⟨0,by omega⟩
  let l : Fin d := ⟨d-1,by omega⟩
  have h : o < l := by change 0 < d-1;omega
  have a : o.val = 0 := rfl
  have c : l.val+1 = d := by dsimp [l];omega
  have v := rational p g a c h
  have y := FiniteLadder.pair p g a c h
  exact ⟨v.1,_,_,y,v.2.1,v.2.2,fun r e t j =>
    FiniteLadder.cost e j y (restored_counts p g h t)⟩

theorem choose (u : 0 < η) : ∃ K : ℕ, 0 < K ∧ 2 / (K:ℝ) < η := by
  obtain ⟨K,h⟩ := exists_nat_gt (2/η)
  have p : (0:ℝ) < K := lt_trans (by positivity) h
  exact ⟨K,by exact_mod_cast p,(div_lt_iff₀ p).mpr (by
    rw [mul_comm];exact (div_lt_iff₀ u).mp h)⟩

theorem jump (p : 0 < r) (h : 4*r ≤ d) (u : 0 < η) :
    ∃ (D : ℕ) (A B : Fin d → ℝ), 0 < D ∧ OnGrid A D ∧ OnGrid B D ∧
      Ladder A B η ∧ ExactCost (localClock d) (band d r) 2 ∧
      ExactCost (ExchangeRead.localFreq A) (band d r) (r+1) := by
  obtain ⟨K,y,t⟩ := choose u
  obtain ⟨c,A,B,a,v,w,g⟩ := explicit (d:=d) (b:=r+1) (by omega) y (by omega)
  exact ⟨_,A,B,c,v,w,PhaseAccuracy.relax a t.le,regular p h,g r p (by omega) (by omega)⟩

theorem finite_time (p : 0 < r) (h : 4*r ≤ d) (u : 0 < η)
    (a : 0 ≤ τ) (k : δ ∈ Set.Ioc 0 (π/2)) :
    ∃ (D : ℕ) (A B : Fin d → ℝ), 0 < D ∧ OnGrid A D ∧ OnGrid B D ∧
      Ladder A B η ∧ ExactCost (ExchangeRead.localFreq A) (band d r) (r+1) ∧
      PhaseAccuracy.Safe (BandFilter.reader d r) (ExchangeRead.localFreq A)
        (band d r) τ BandFilter.delay (BandRead.rate d r) δ := by
  have l : 0 < PhaseAccuracy.budget τ := by unfold PhaseAccuracy.budget;positivity
  have v := div_pos k.1 l
  obtain ⟨D,A,B,y,w,z,b,_,g⟩ := jump p h (lt_min u v)
  have e := PhaseAccuracy.relax b (min_le_right ..)
  have c : δ / PhaseAccuracy.budget τ * PhaseAccuracy.budget τ = δ :=
    div_mul_cancel₀ _ l.ne'
  have q := PhaseAccuracy.safe e p h (by rw [c];exact ⟨k.1.le,k.2⟩)
  rw [c] at q
  exact ⟨D,A,B,y,w,z,PhaseAccuracy.relax b (min_le_left ..),g,q⟩

end ClockNetwork.FiniteLadder

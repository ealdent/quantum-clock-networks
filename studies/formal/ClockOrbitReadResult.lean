import Formal.ClockOrbitReadThreshold

/-!
Read the exact threshold directly from row ranks, or
test the full support for existence of any finite scheme.
For a bipartite clock the level H is the total energy
and F is the energy on the shifted side.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OrbitRead
open Readout Resonance Register Offset Apparatus Grouped

open CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}

variable {n : ℕ}

theorem ranks (h : State ρ) (g : ExchangeRead.Stationary H ρ) :
    Achievable H F ρ n ↔ ∃ S : Finset Z, S.card ≤ n ∧
      (rows ρ S).rank + 1 = S.card ∧
      (∀ i ∈ S, (rows ρ (S.erase i)).rank = S.card - 1) ∧
      ∃ i ∈ S, ∃ j ∈ S, F i ≠ F j := by
  simp only [classification h g,CircuitRead.subset,CircuitRead.test,and_assoc]

theorem finite (h : State ρ) (g : ExchangeRead.Stationary H ρ) :
    (∃ n, Achievable H F ρ n) ↔ Fails F ρ univ := by
  constructor
  · rintro ⟨n,p⟩ k
    obtain ⟨S,_,m⟩ := (classification h g).mp p
    exact m (smaller k (subset_univ S))
  exact fun e => ⟨_,(classification h g).mpr (capped.mpr e)⟩

theorem budget (h : State ρ) (g : ExchangeRead.Stationary H ρ) :
    (∃ n, Achievable H F ρ n) ↔ Achievable H F ρ (ρ.rank + 1) :=
  (finite h g).trans (capped.symm.trans (classification h g).symm)

theorem stationary {X Y : Type} [Fintype X] [Fintype Y]
    {A : X → ℝ} {B : Y → ℝ} {τ : Mat (X × Y)} (h : State τ)
    (g : Commute (totalLaw A B) τ) :
    Achievable (EnergyShell.energy A B) (ExchangeRead.localFreq A) τ n ↔
      Enough (ExchangeRead.localFreq A) τ n :=
  classification h (ExchangeRead.fixed g)

theorem noise (h : State ρ) (F H : Z → ℝ) {a : ℝ} (u : 0 ≤ a) (v : a < 1) :
    ¬Achievable H F (Abstain.fade a ρ) n := by
  intro p
  obtain ⟨S,_,b⟩ := obstruction (Abstain.source h u v.le) (opportunity p)
  exact b (smaller (Batch.stable h u v F) (subset_univ S))

end ClockNetwork.OrbitRead

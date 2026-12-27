import Formal.ClockPhaseDriftLocal

/-!
A single successful event somewhere on a short segment,
with exact exclusion over that segment, already costs as
many inputs as a uniform separately conserving reader
for every shared diagonal phase.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseDrift
open Readout Resonance Register Offset Apparatus Grouped

open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}
open ToneRead (spin signed)
variable {G : Z → ℝ} {a : I → ℝ} {δ : ℝ} {n : ℕ}


def Possible (K : (Z → ℂ) → Prop) (F : Z → ℝ) (ρ : Mat Z) (n : ℕ) :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ n ∧
    ∃ (a : I → ℝ) (M : Operator (I → Z)) (f : Bool), Effect M ∧
      (∀ e, K e → Batch.chance M F ρ a e (!f) = 0) ∧
      ∃ e, K e ∧ 0 < Batch.chance M F ρ a e f

variable {K : (Z → ℂ) → Prop}

theorem sufficient (u : ∀ e, K e → UnitPhases e)
    (z : ∃ e, K e) (c : Achievable H F ρ n) : Possible K F ρ n := by
  obtain ⟨e,p⟩ := z
  obtain ⟨I,b,r,a,U,v⟩ := c
  refine ⟨I,b,r,a,U true,true,(Abstain.proper.mpr v.measurement).1 true,
    fun d q => v.exact true d (u d q),e,p,?_⟩
  have l : Legal H (U true) := v.laws (some true)
  rw [blind l (u e p)]
  exact v.reports true

theorem classification (h : State ρ) (g : ExchangeRead.Stationary H ρ)
    (p : UnitPhases d) (c : Resolves G ρ) (b : 0 < δ)
    (u : ∀ e, K e → UnitPhases e) (r : ∀ e, Segment G d δ e → K e) :
    Possible K F ρ n ↔ Achievable H F ρ n := by
  refine ⟨?_,sufficient u ⟨_,r _ ⟨0,⟨le_rfl,b⟩,rfl⟩⟩⟩
  rintro ⟨I,y,k,a,M,f,l,w,e,q,v⟩
  apply (OrbitRead.equal_cost h g).mpr
  exact ⟨I,y,k,a,M,f,l,(extend h l p c b).mp (fun e x => w e (r e x)),e,u e q,v⟩

theorem segment (h : State ρ) (g : ExchangeRead.Stationary H ρ)
    (p : UnitPhases d) (c : Resolves G ρ) (b : 0 < δ) :
    Possible (Segment G d δ) F ρ n ↔ Enough F ρ n :=
  (classification h g p c b (fun _ => unit_segment p) (fun _ x => x)).trans
    (OrbitRead.classification h g)

theorem origin (h : State ρ) (g : ExchangeRead.Stationary H ρ)
    (c : Resolves F ρ) (b : 0 < δ) :
    Possible (Segment F 1 δ) F ρ n ↔ Enough F ρ n :=
  segment h g OrbitRead.one c b

end ClockNetwork.PhaseDrift

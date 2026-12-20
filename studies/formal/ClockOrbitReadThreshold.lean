import Formal.ClockOrbitReadReports

/-!
Classify all finite preparation budgets. Even the weak
request for a single conclusive event at some favorable
phase has the same threshold as two uniform, separately
energy-conserving reports.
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

-- Use the same classical equality instances as in Batch.chance and BinarySign.mat.
attribute [-instance] Subtype.instDecidableEq Fintype.decidablePiFintype

def Achievable (H F : Z → ℝ) (ρ : Mat Z) (n : ℕ) :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ n ∧
    ∃ (a : I → ℝ) (U : Bool → Operator (I → Z)), Conclusive H F ρ a U

def Opportunity (F : Z → ℝ) (ρ : Mat Z) (n : ℕ) :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ n ∧
    ∃ (a : I → ℝ) (M : Operator (I → Z)) (f : Bool), Effect M ∧
      (∀ d, UnitPhases d → Batch.chance M F ρ a d (!f) = 0) ∧
      ∃ d, UnitPhases d ∧ 0 < Batch.chance M F ρ a d f

variable {n : ℕ}

theorem opportunity (c : Achievable H F ρ n) : Opportunity F ρ n := by
  obtain ⟨I,b,p,a,U,e⟩ := c
  exact ⟨I,b,p,a,U true,true,(Abstain.proper.mpr e.measurement).1 true,
    e.exact true,1,one,e.reports true⟩

theorem obstruction (h : State ρ) (p : Opportunity F ρ n) : Enough F ρ n := by
  obtain ⟨I,b,u,a,M,f,y,e,d,r,t⟩ := p
  obtain ⟨S,k,l⟩ := Batch.lower h y e r t
  exact ⟨S,k.trans u,l⟩

theorem attain (h : State ρ) (g : ExchangeRead.Stationary H ρ)
    (p : Enough F ρ n) (b : ExchangeRead.Short F s) :
    ∃ S : Finset Z, S.card ≤ n ∧ S.card ≤ ρ.rank + 1 ∧
      ∃ k : S, Conclusive H F ρ (delays k s) (reader F (delays k s)) := by
  obtain ⟨S,a,m⟩ := exists_minimal p
  obtain ⟨i,e,j,r,c⟩ := spans m.fails
  exact ⟨S,a,bound m,⟨i,e⟩,construct h g m b ⟨i,e⟩ ⟨j,r⟩ c⟩

theorem classification (h : State ρ) (g : ExchangeRead.Stationary H ρ) :
    Achievable H F ρ n ↔ Enough F ρ n := by
  refine ⟨fun c => obstruction h (opportunity c),fun e => ?_⟩
  obtain ⟨S,p,_,k,u⟩ := attain h g e (ExchangeRead.short F)
  exact ⟨S,inferInstance,(Fintype.card_coe S).le.trans p,_,_,u⟩

theorem equal_cost (h : State ρ) (g : ExchangeRead.Stationary H ρ) :
    Achievable H F ρ n ↔ Opportunity F ρ n :=
  ⟨opportunity,fun e => (classification h g).mpr (obstruction h e)⟩

end ClockNetwork.OrbitRead

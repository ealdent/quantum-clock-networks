import Formal.ClockFrozenLottery

/-!
A conclusive forward effect, a conclusive reverse effect,
and the remaining inconclusive effect. The equivalence
with a three-outcome POVM keeps the conclusive rate
separate from its conditional accuracy.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Abstain
open Readout Resonance Register Offset Apparatus Grouped

open ExchangeRead BinaryStates BinarySign EnergyShell Selection Witness Real
open Frozen (pop)
open scoped ComplexConjugate
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {T : Operator Z} {U : Bool → Operator Z}
variable {M : Operator (Z × Z)} {V : Bool → Operator (Z × Z)} {x y : Z × Z}

def Device (U : Bool → Operator Z) := (∀ f, Effect (U f)) ∧ Effect (U true + U false)
def record (U : Bool → Operator Z) (k : Option Bool) :=
  match k with
  | some f => U f
  | none => 1 - (U true + U false)

theorem complement (g : Effect T) : Effect (1-T) := by
  have e (u : Z → ℂ) : mean (1-T) u = weight u - mean T u := by
    rw [mean,LinearMap.sub_apply,Module.End.one_apply,dot_sub_r,dot_self,Complex.sub_re,
      Complex.ofReal_re,mean]
  refine ⟨?_,fun u => by rw [e];exact sub_nonneg.mpr (g.upper _),
    fun u => by rw [e];exact sub_le_self _ (g.lower _)⟩
  intro u v
  simp only [LinearMap.sub_apply,Module.End.one_apply,dot_sub_r,dot_sub_l,g.herm u v]

theorem proper : Device U ↔ Reservoir.POVM (record U) := by
  constructor
  · rintro ⟨p,q⟩
    constructor
    · rintro (_|f)
      · exact complement q
      exact p f
    rw [Fintype.sum_option,Fintype.sum_bool]
    simp [record]
  intro h
  refine ⟨fun f => h.1 (some f),?_⟩
  have p := complement (h.1 none)
  simpa only [record,sub_sub_cancel] using p

theorem exact_sum (A : Option Bool → Operator Z) (h : Reservoir.POVM A) :
    A = record (fun f => A (some f)) := by
  have e := h.2
  rw [Fintype.sum_option,Fintype.sum_bool] at e
  funext k;cases k
  · exact eq_sub_of_add_eq e
  rfl

def answer (V : Bool → Operator (Z × Z)) (F : Z → ℝ) (ρ : Mat Z) (t s : ℝ)
    (label input : Bool) :=
  BinaryStates.probability (V label) (twins F ρ t s input)

def Certain (V : Bool → Operator (Z × Z)) (F : Z → ℝ) (ρ : Mat Z) (t s : ℝ) :=
  ∀ d, UnitPhases d → ∀ f, answer V F (rotate d ρ) t s f (!f) = 0

end ClockNetwork.Abstain

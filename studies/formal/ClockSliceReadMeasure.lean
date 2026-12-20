import Formal.ClockSliceReadSymmetry

/-!
Combine the two rank-one tests with an explicit abstention. All three outputs respect the common drift and every diagonal symmetry of the input.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SliceRead
open Readout Resonance Register Offset Apparatus Grouped

open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}
open ToneRead (spin signed)
variable {G W : Z → ℝ} {a : I → ℝ} {δ : ℝ} {n : ℕ}
variable {D E : Z → ℂ} {x y : Z} {z : ℝ}
variable {L : Form Z}


theorem complement {U : Operator Z} (a : Legal W ρ T) (b : Legal W ρ U) :
    Legal W ρ (1 - (T + U)) :=
  ⟨Abstain.residual a.1 b.1,fun H g => Abstain.residual (a.2 H g) (b.2 H g)⟩

def Reports (W : Z → ℝ) (ρ : Mat Z) (D E : Z → ℂ) :=
  ∃ U : Bool → Operator Z, Reservoir.POVM (Abstain.record U) ∧
    (∀ k, Legal W ρ (Abstain.record U k)) ∧
    Silent (U true) W ρ D ∧ Silent (U false) W ρ E ∧
    ∃ r : ℝ, 0 < r ∧ ∀ t, r ≤ chance (U true) W ρ E t ∧ r ≤ chance (U false) W ρ D t

theorem measure (h : State ρ) (p : UnitPhases D) (q : UnitPhases E)
    (m : Conflict W ρ (E / D)) : Reports W ρ D E := by
  obtain ⟨L,a,b,c⟩ := detect h p q m
  obtain ⟨K,x,y,z⟩ := detect h q p (reverse m)
  let A : Bool → Form Z := fun f => if f then L else K
  refine ⟨fun f => click (A f),Abstain.proper.mp (OrbitRead.device A),?_,b,y,
    _,lt_min (c 0) (z 0),fun t => ?_⟩
  · rintro (_|f)
    · exact complement a x
    cases f
    · exact x
    exact a
  change min _ _ ≤ chance (click L) W ρ E t ∧ min _ _ ≤ chance (click K) W ρ D t
  simp only [constant a.1,constant x.1]
  exact ⟨min_le_left _ _,min_le_right _ _⟩

theorem lucky (a : Reports W ρ D E) : Possible W ρ D E := by
  obtain ⟨U,g,_,b,_,r,p,q⟩ := a
  exact ⟨U true,(Abstain.proper.mpr g).1 true,b,0,p.trans_le (q 0).1⟩

theorem criterion (h : State ρ) (p : UnitPhases D) (q : UnitPhases E) :
    Possible W ρ D E ↔ Conflict W ρ (E / D) :=
  ⟨need h p q,fun m => lucky (measure h p q m)⟩

theorem uniform (h : State ρ) (p : UnitPhases D) (q : UnitPhases E) :
    Reports W ρ D E ↔ Possible W ρ D E :=
  ⟨lucky,fun a => measure h p q (need h p q a)⟩

end ClockNetwork.SliceRead

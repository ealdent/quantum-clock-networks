import Formal.ClockTwinFamilyMargin

/-!
The sources are shared by the two banks. Uniformity of the six-port gain needs the closure to exclude each self-reflected law, while distinct reflected partners are harmless.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TwinFamily
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open BinarySign (op mat)
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open UnitaryClock (Model)
open ShellSign (Allowed)
open scoped Matrix ComplexOrder MatrixOrder Kronecker ComplexConjugate Matrix.Norms.Frobenius
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {U : Mat X} {V : Mat Y} {C : Model U} {B : Model V}
variable {x : X → ℂ} {y : Y → ℂ}
variable {d : I → ℝ} {l : J → ℝ} {t s a b : ℝ}
open RelativeClock (Order parity mark Ports success)
open Filter Topology
local instance (priority := 2000) : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a=b)
variable {n : ℕ} {δ : ℝ}
open TwinMinimum (Query rate)
open OddTrial (limits)
open GridLaw (Safe dates)
open RayFrame (Normal)
variable {A : Type} {f : A → X → ℂ} {s₀ : ℝ}
variable {W R : Mat (X × X)}

def Clear (C : Model U) (f : A → X → ℂ) :=
  ∀ x ∈ limits f, ¬ OddLag.Balanced C x

def Margin (C : Model U) (f : A → X → ℂ) (n : ℕ) (t : ℝ) :=
  ∃ ε > (0:ℝ), ∀ i, ε ≤ gain C (f i) n t

omit [Fintype X] in
theorem extend {F : (X → ℂ) → ℝ} (c : Continuous F)
    (b : ∀ i, s₀ ≤ F (f i)) (a : x ∈ limits f) : s₀ ≤ F x := by
  have j : Set.range f ⊆ {y | s₀ ≤ F y} := by
    rintro _ ⟨i,rfl⟩
    exact b i
  exact closure_minimal j (isClosed_le continuous_const c) a

theorem margin (C : Model U) (e : Normal f) (r : Fintype.card X ≤ n+2)
    (h : Safe t (n+2)) : Margin C f n t ↔ Clear C f := by
  have p (x : X → ℂ) (a : x ∈ limits f) :=
    positive C (show dot x x = 1 from OddTrial.normed e ⟨x,a⟩) r h
  have c := continuous_gain C n t
  constructor
  · rintro ⟨ε,b,u⟩ x a
    exact (p x a).mp (b.trans_le (extend c u a))
  intro z
  rcases isEmpty_or_nonempty A with a|a
  · exact ⟨1,one_pos,fun j => isEmptyElim j⟩
  obtain ⟨i⟩ := a
  have m (j : A) : f j ∈ limits f := subset_closure (Set.mem_range_self _)
  obtain ⟨x,v,d⟩ := (OddTrial.bounded e).exists_isMinOn ⟨_,m i⟩ c.continuousOn
  exact ⟨_,(p x v).mpr (z x v),fun j => d (m j)⟩

theorem finite [Fintype A] (C : Model U) (f : A → X → ℂ) :
    Clear C f ↔ ∀ i, ¬ OddLag.Balanced C (f i) := by
  rw [Clear,limits,(Set.finite_range f).isClosed.closure_eq]
  simp only [Set.forall_mem_range]

end ClockNetwork.TwinFamily

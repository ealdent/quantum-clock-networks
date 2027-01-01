import ClockFlow.PhaseSplit
import ClockFlow.PhaseNecessary

/-! One and the same hidden source explains every binary coherent comparison exactly when the occupied actions commute and preserve the source. -/
noncomputable section
namespace ClockFlow.PhaseLaw
open Matrix Finset Conserving
open Order (archive stack)
open Tag (complete weight)
open Coherence (superpose rangeTest)
open Answer (dot)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R A U V X : Operator I} {K T : L → Operator I} {z : ℂ}
variable {G : Type*} {F : G → Operator I} {s : Finset G}

variable {B C : G → L → Operator I}

def model (F : G → Operator I) (R : Operator I) (B C : G → L → Operator I) :=
  ∃ D : Type, ∃ _ : Fintype D, ∃ W : D → Operator I, ∃ a : G → D → ℂ,
    (∀ d, 0≤W d) ∧ (∑ d, W d=R) ∧ (∀ i d, ‖a i d‖=1) ∧
    ∀ i, mixture (B i) (C i) (a i) W=archive (through (B i) (C i) (F i)) R

omit [DecidableEq L] in
theorem necessary (u : ∀ i, F i ∈ unitary (Operator I))
    (b : ∀ i, complete (B i)) (c : ∀ i, complete (C i))
    (m : model F R B C) : compatible F R := by
  obtain ⟨D,inst,W,a,w,r,z,h⟩ := m
  have k (i : G) := (criterion (b i) (c i) (u i) w r).mp (h i)
  exact required u w r fun i d => ⟨_,z i d,k i d⟩

omit [DecidableEq L] in
omit [Fintype L] in
theorem construct [Fintype G] (u : ∀ i, F i ∈ unitary (Operator I)) (r : 0≤R)
    (c : compatible F R) (B C : G → L → Operator I) : model F R B C := by
  obtain ⟨D,inst,W,m⟩ := simultaneous univ u r c
  have h (i : G) (d : D) : ∃ z : ℂ, ‖z‖=1 ∧ F i*W d=z • W d :=
    m.known i (mem_univ i) d
  choose a z k using h
  exact ⟨D,inst,W,a,m.pos,m.add,z,fun i => combination _ _ m.pos m.add (k i)⟩

omit [DecidableEq L] in
theorem iff_compatible [Fintype G] (u : ∀ i, F i ∈ unitary (Operator I)) (r : 0≤R)
    (b : ∀ i, complete (B i)) (c : ∀ i, complete (C i)) :
    model F R B C ↔ compatible F R :=
  ⟨necessary u b c,fun t => construct u r t B C⟩

end ClockFlow.PhaseLaw

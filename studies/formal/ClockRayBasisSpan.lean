import Formal.ClockRayBasisPhase

/-!
Start with one ray and keep joining nonorthogonal rays. The common scalar then determines the projective action on the entire linear span.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RayBasis
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X]
variable {U V : Mat X} {x y : X → ℂ} {a b : ℂ}
variable {f g : Y → X → ℂ} {s t r : Finset Y} {i j : Y}

def space (f : Y → X → ℂ) (s : Finset Y) := Submodule.span ℂ (f '' (s : Set Y))
def rank (f : Y → X → ℂ) (s : Finset Y) := Module.finrank ℂ (space f s)

omit [Fintype X] in
theorem member (f : Y → X → ℂ) (h : i ∈ s) : f i ∈ space f s :=
  Submodule.subset_span ⟨_,h,rfl⟩

omit [Fintype X] in
theorem mono (f : Y → X → ℂ) (h : s ⊆ t) : space f s ≤ space f t :=
  Submodule.span_mono (Set.image_mono h)

theorem one (h : Normal f) (i : Y) : Together f {i} := by
  intro U V u v e
  obtain ⟨a,w,k⟩ := single_phase h u v (e i (mem_singleton_self _))
  exact ⟨a,w,by simpa using k⟩

theorem attach (h : Normal f) (p : Together f s) (b : i ∈ s) (q : dot (f i) (f j) ≠ 0) :
    Together f (insert j s) := by
  intro U V u v e
  obtain ⟨a,w,k⟩ := p U V u v (fun l t => e l (mem_insert_of_mem t))
  obtain ⟨c,_,m⟩ := single_phase h u v (e j (mem_insert_self ..))
  rw [equalize u v (k i b) m w q] at m
  refine ⟨a,w,?_⟩
  intro l t
  rcases mem_insert.mp t with rfl|r
  · exact m
  exact k _ r

theorem extend (h : ∀ i ∈ s, U *ᵥ f i = a • (V *ᵥ f i)) (e : x ∈ space f s) :
    U *ᵥ x = a • (V *ᵥ x) := by
  induction e using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,t,rfl⟩ := hx
    exact h i t
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mulVec_add,Matrix.mulVec_add,smul_add,hx,hy]
  | smul b x _ hx => rw [Matrix.mulVec_smul,Matrix.mulVec_smul,hx,smul_comm]

theorem fixes (p : Together f s) (u : BasisChange U) (v : BasisChange V)
    (e : Agree f s U V) (t : x ∈ space f s) : changeBasis U (ray x) = changeBasis V (ray x) := by
  obtain ⟨a,w,h⟩ := p U V u v e
  rw [send,send,extend h t,Quadrature.scaled,w,one_smul]

end ClockNetwork.RayBasis

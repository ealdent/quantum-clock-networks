import Formal.ClockUnitaryAverageNorm

/-!
The closed convex hull of a finite-dimensional conjugation orbit is compact. Each allowed conjugation keeps this set invariant.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryAverage
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
open BinarySign (op mat)
open CycleProbe (changeBasis)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.Frobenius
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {G : Set (Mat Z)}

structure Actions (G : Set (Mat Z)) : Prop where
  id : 1 ∈ G
  mul : ∀ U ∈ G, ∀ V ∈ G, U * V ∈ G
  preserves : ∀ U ∈ G, U.conjTranspose * U = 1

def orbit (G : Set (Mat Z)) (A : Mat Z) := (fun U => changeBasis U A) '' G

def mixes (G : Set (Mat Z)) (A : Mat Z) := closure (convexHull ℝ (orbit G A))

theorem entry (g : Actions G) (A : Mat Z) : A ∈ mixes G A :=
  subset_closure (subset_convexHull ℝ _ ⟨1,g.id,by simp [changeBasis]⟩)

theorem compact (g : Actions G) (A : Mat Z) : IsCompact (mixes G A) := by
  apply (isCompact_closedBall (0 : Mat Z) ‖A‖).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  apply convexHull_min _ (convex_closedBall _ _)
  rintro _ ⟨U,p,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right,iso (g.preserves U p)]

theorem convex (G : Set (Mat Z)) (A : Mat Z) : Convex ℝ (mixes G A) :=
  (convex_convexHull ℝ _).closure

def action (U : Mat Z) : Mat Z →ₗ[ℝ] Mat Z where
  toFun := changeBasis U
  map_add' A B := by rw [changeBasis,mul_add,add_mul];rfl
  map_smul' c A := by rw [changeBasis,Matrix.mul_smul,Matrix.smul_mul];rfl

theorem stays (g : Actions G) (p : U ∈ G) (a : B ∈ mixes G A) :
    changeBasis U B ∈ mixes G A := by
  have f : Continuous (action U) := (action U).continuous_of_finiteDimensional
  have h : (action U) '' orbit G A ⊆ orbit G A := by
    rintro _ ⟨_,⟨V,v,rfl⟩,rfl⟩
    refine ⟨U*V,g.mul _ p _ v,?_⟩
    change changeBasis (U*V) A = changeBasis U (changeBasis V A)
    simp only [changeBasis,Matrix.conjTranspose_mul,mul_assoc]
  apply closure_mono (convexHull_mono h)
  rw [← LinearMap.image_convexHull]
  exact image_closure_subset_closure_image f ⟨_,a,rfl⟩

end ClockNetwork.UnitaryAverage

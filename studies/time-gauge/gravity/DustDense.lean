import DustBand
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Polynomials fill the chosen Hilbert space

The complex polynomials in a real coordinate form a self-adjoint
algebra separating points. Stone-Weierstrass gives uniform density
and finite-measure approximation gives density in the Hilbert norm.
-/
noncomputable section
namespace DustEnergy.Band
open MeasureTheory Set
open scoped Polynomial
variable (B : Band)

theorem uniform_dense : DenseRange (Polynomial.aeval (R := ℂ) B.coordinate) := by
  let A := StarAlgebra.adjoin ℂ {B.coordinate}
  have sep : A.SeparatesPoints := by
    intro x y h
    refine ⟨B.coordinate, ⟨B.coordinate, ?_, rfl⟩, fun e => h (B.coordinate_injective e)⟩
    exact StarAlgebra.subset_adjoin ℂ _ (mem_singleton B.coordinate)
  have ht := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A sep
  have hr : range (Polynomial.aeval (R := ℂ) B.coordinate) = (A : Set C(B.Point, ℂ)) := by
    change _ = (A.toSubalgebra : Set C(B.Point, ℂ))
    rw [show A.toSubalgebra = Algebra.adjoin ℂ {B.coordinate} by
      simp [A, StarAlgebra.adjoin_toSubalgebra, Set.star_singleton], Algebra.adjoin_singleton_eq_range_aeval]
    rfl
  rw [DenseRange, hr, dense_iff_closure_eq]
  change (A.topologicalClosure : Set C(B.Point, ℂ)) = _
  rw [ht]
  rfl

theorem realize_dense : DenseRange B.realize := by
  have hp : DenseRange B.put :=
    ContinuousMap.toLp_denseRange ℂ B.μ ℂ (by norm_num)
  exact hp.comp B.uniform_dense B.put.continuous

#print axioms uniform_dense
#print axioms realize_dense
end DustEnergy.Band

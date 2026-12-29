import DustHilbertSum
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Applying the same bounded operator in every tower

The diagonal assignment is a contractive unital algebra homomorphism
and preserves the adjoint. It is valid for any number of towers.
-/

noncomputable section
namespace DustEnergy
namespace CountingSum
open MeasureTheory Filter
open scoped InnerProductSpace
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable (I V : Type) [MeasurableSpace I] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

abbrev Space := Lp V 2 (Measure.count : Measure I)

private def amplify : (V →L[ℂ] V) →ₗ[ℂ] (Space I V →L[ℂ] Space I V) where
  toFun A := A.compLpL 2 Measure.count
  map_add' A C := ContinuousLinearMap.add_compLpL A C
  map_smul' z A := ContinuousLinearMap.smul_compLpL z A

private theorem apply_at (A : V →L[ℂ] V) (f : Space I V) (i : I) :
    amplify I V A f i = A (f i) :=
  Measure.ae_count_iff.mp (A.coeFn_compLpL f) i

def diagonal : (V →L[ℂ] V) →ₐ[ℂ] (Space I V →L[ℂ] Space I V) :=
  AlgHom.ofLinearMap (amplify I V)
    (by
      refine ContinuousLinearMap.ext fun f => Lp.ext (Measure.ae_count_iff.mpr fun i => ?_)
      exact apply_at I V 1 f i)
    (by
      intro A C
      refine ContinuousLinearMap.ext fun f => Lp.ext (Measure.ae_count_iff.mpr fun i => ?_)
      change amplify I V (A*C) f i = amplify I V A (amplify I V C f) i
      rw [apply_at, apply_at, apply_at, ContinuousLinearMap.mul_apply])

theorem bound (A : V →L[ℂ] V) : ‖diagonal I V A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.norm_compLpL_le A

theorem continuous : Continuous (diagonal I V) := by
  have lip : LipschitzWith 1 (diagonal I V) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro A C
    rw [dist_eq_norm A C, NNReal.coe_one, one_mul, dist_eq_norm (diagonal I V A) (diagonal I V C), ← map_sub]
    exact bound I V _
  exact lip.continuous

theorem adjoint [CompleteSpace V] (A : V →L[ℂ] V) :
    star (diagonal I V A) = diagonal I V (star A) := by
  refine ContinuousLinearMap.ext fun f => ext_inner_left ℂ fun g => ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  refine Eventually.of_forall fun i => ?_
  change ⟪amplify I V A g i, f i⟫_ℂ = ⟪g i, amplify I V (star A) f i⟫_ℂ
  rw [apply_at, apply_at, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

end CountingSum

namespace Towers
open MeasureTheory
variable {W : Type} [AddCommGroup W] [Module ℂ W] {H : Module.End ℂ W}
variable (T : Towers H) (B : Band)

def diagonal : (B.Space →L[ℂ] B.Space) →ₐ[ℂ] (T.Space B →L[ℂ] T.Space B) :=
  CountingSum.diagonal T.Index B.Space

theorem component_diagonal (A : B.Space →L[ℂ] B.Space) (f : T.Space B) (i : T.Index) :
    T.component B i (T.diagonal B A f) = A (T.component B i f) :=
  Measure.ae_count_iff.mp (A.coeFn_compLpL f) i

theorem diagonal_bound (A : B.Space →L[ℂ] B.Space) : ‖T.diagonal B A‖ ≤ ‖A‖ :=
  CountingSum.bound _ _ _

theorem diagonal_continuous : Continuous (T.diagonal B) := CountingSum.continuous _ _

theorem diagonal_star (A : B.Space →L[ℂ] B.Space) :
    star (T.diagonal B A) = T.diagonal B (star A) := CountingSum.adjoint _ _ _

#print axioms component_diagonal
#print axioms diagonal_bound
#print axioms diagonal_continuous
#print axioms diagonal_star
end Towers
end DustEnergy

import TorusQuadraticInstruments
import Mathlib.Topology.Algebra.StarSubalgebra

/-! # Norm closure of the finite wave instruments -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set Topology
open scoped InnerProductSpace ComplexConjugate
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (End)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 350000

namespace Closure

variable {A : Type*} [MetricSpace A] [Semiring A] [StarRing A] [Algebra ℂ A]
  [StarModule ℂ A] [IsTopologicalSemiring A] [ContinuousStar A] {S : StarSubalgebra ℂ A}

theorem topological (B : Type*) [NormedRing B] : IsTopologicalSemiring B := inferInstance

/-- The dense isometric inclusion into the norm closure. -/
def inc (S : StarSubalgebra ℂ A) : S →⋆ₐ[ℂ] S.topologicalClosure :=
  StarSubalgebra.inclusion S.le_topologicalClosure

theorem inc_isometry (S : StarSubalgebra ℂ A) : Isometry (inc S) := by
  intro x y
  rfl

theorem inc_dense (S : StarSubalgebra ℂ A) : DenseRange (inc S) := by
  change DenseRange (Set.inclusion S.le_topologicalClosure)
  simp [-SetLike.coe_sort_coe]

end Closure

theorem end_star_continuous : ContinuousStar End :=
  ⟨(ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=↥AntiWick.Infinite.neutral)
    (F:=↥AntiWick.Infinite.neutral)).continuous⟩

attribute [local instance] end_star_continuous
local instance : IsTopologicalSemiring End := Closure.topological End

/-- Operator norm closure inside the bounded physical endomorphisms. -/
def completed : StarSubalgebra ℂ End := instruments.topologicalClosure

theorem completed_coe : (completed : Set End) = _root_.closure (instruments : Set End) := rfl

theorem completed_closed : IsClosed (completed : Set End) := isClosed_closure

instance completed_complete : CompleteSpace completed :=
  completed_closed.completeSpace_coe

def includeOp : instruments →⋆ₐ[ℂ] completed := Closure.inc instruments

@[simp] theorem includeOp_val (Q : instruments) : (includeOp Q).val = Q.val := rfl

theorem includeOp_dense : DenseRange includeOp := Closure.inc_dense instruments

theorem includeOp_isometry : Isometry includeOp := Closure.inc_isometry instruments

theorem includeOp_approx (P : completed) {ε : ℝ} (he : 0 < ε) :
    ∃ Q : instruments, ‖P.val-Q.val‖ < ε := by
  obtain ⟨Q,hQ⟩ := Metric.denseRange_iff.mp includeOp_dense P ε he
  exact ⟨Q,(dist_eq_norm_sub P.val Q.val).symm.trans_lt hQ⟩

#print axioms includeOp_dense
#print axioms includeOp_approx
#print axioms completed_complete
end ADM.Quantum.Osgood.Quadratic

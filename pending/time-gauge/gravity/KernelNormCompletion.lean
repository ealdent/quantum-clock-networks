import KernelNormPolar
import Mathlib.Analysis.InnerProductSpace.Completion

/-! # Completion of a possibly degenerate quadratic input space

The type alias separates the new seminorm from any previous topology
on the algebraic test domain. Completion identifies every null difference.
-/
noncomputable section
namespace ADM.Quantum.KernelNorm.Quadratic
open UniformSpace
open scoped InnerProductSpace
set_option maxHeartbeats 780000
set_option synthInstance.maxHeartbeats 200000

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def Carrier (_a : Quadratic V) := V

variable (a : Quadratic V)

instance carrierGroup : AddCommGroup a.Carrier := inferInstanceAs (AddCommGroup V)

instance carrierModule : Module ℂ a.Carrier := inferInstanceAs (Module ℂ V)

def lift : V ≃ₗ[ℂ] a.Carrier :=
  { toFun := fun x => x
    invFun := fun x => x
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private def polar : PreInnerProductSpace.Core ℂ a.Carrier := a.core

instance seminorm : SeminormedAddCommGroup a.Carrier :=
  letI := a.polar
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)

instance innerSpace : InnerProductSpace ℂ a.Carrier :=
  letI := a.polar
  letI : NormedSpace ℂ a.Carrier := InnerProductSpace.Core.toNormedSpace
  { a.polar with
    norm_sq_eq_re_inner := fun x => by
      change Real.sqrt (a.form x x).re ^ 2 = (a.form x x).re
      rw [a.form_self,Real.sq_sqrt (a.pos _)] }

abbrev Space := Completion a.Carrier

def into : a.Carrier →ₗᵢ[ℂ] a.Space := Completion.toComplₗᵢ

def embed : V →ₗ[ℂ] a.Space := a.into.toLinearMap.comp a.lift.toLinearMap

theorem into_dense : DenseRange a.into := Completion.denseRange_coe

theorem dense : DenseRange a.embed := by
  intro x
  refine closure_mono ?_ (a.into_dense x)
  rintro _ ⟨y,rfl⟩
  exact ⟨a.lift.symm y, rfl⟩

theorem embed_norm (x : V) : ‖a.embed x‖^2 = a.q x := by
  change ‖a.into (a.lift x)‖^2 = a.q x
  rw [LinearIsometry.norm_map, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact a.form_self x

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  (A : V →ₗ[ℂ] E) (C : ℝ) (h : ∀ x, ‖A x‖ ≤ C * ‖a.embed x‖)

private def raw : a.Carrier →L[ℂ] E :=
  (A.comp a.lift.symm.toLinearMap).mkContinuous C (by
    intro x
    have e := h (a.lift.symm x)
    change ‖A (a.lift.symm x)‖ ≤ C * ‖a.into x‖ at e
    rw [LinearIsometry.norm_map] at e
    exact e)

/-- A bounded output on all algebraic tests descends to and extends
over the completion without an injectivity assumption on the sampler. -/
def extend : a.Space →L[ℂ] E :=
  (a.raw A C h).extend a.into.toContinuousLinearMap a.into_dense a.into.isometry.isUniformInducing

theorem extend_embed (x : V) : a.extend A C h (a.embed x) = A x :=
  ContinuousLinearMap.extend_eq (a.raw A C h) a.into.toContinuousLinearMap
    a.into_dense a.into.isometry.isUniformInducing (a.lift x)

theorem extend_bound (x : a.Space) : ‖a.extend A C h x‖ ≤ C * ‖x‖ := by
  refine a.dense.induction_on x
    (isClosed_le (a.extend A C h).continuous.norm (continuous_const.mul continuous_norm)) ?_
  intro y
  rw [a.extend_embed]
  exact h y

#print axioms innerSpace
#print axioms embed_norm
#print axioms dense
#print axioms extend_embed
#print axioms extend_bound
end ADM.Quantum.KernelNorm.Quadratic

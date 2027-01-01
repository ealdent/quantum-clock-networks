import TorusUnitaryExistence

/-! # The two-parameter unitary groupoid and the exact strong Schrödinger equation -/
noncomputable section
namespace ADM.Quantum.TorusUnitary
open Set Filter
open scoped Topology InnerProductSpace NNReal ComplexConjugate
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 800000

namespace Path
attribute [local instance] realE
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable (A : Path E) (κ s t u : ℝ)

/-- The operator from initial time s to final time t. -/
def U : E →L[ℂ] E := (A.exists_flow κ s 1).choose t

@[simp] theorem U_self : A.U κ s s = 1 :=
  (A.exists_flow κ s 1).choose_spec.1

theorem U_flow : A.Flow κ univ (A.U κ s) :=
  (A.exists_flow κ s 1).choose_spec.2

theorem U_derivative :
    HasDerivAt (A.U κ s) ((A.generator κ t).comp (A.U κ s t)) t :=
  A.U_flow κ s t (mem_univ _)

theorem U_continuous : Continuous (A.U κ s) :=
  continuous_iff_continuousAt.mpr fun t => (A.U_derivative κ s t).continuousAt

theorem U_solves (x : E) : A.Solves κ univ (fun t => A.U κ s t x) :=
  (A.U_flow κ s).apply x

theorem U_unique {x : ℝ → E} (h : A.Solves κ univ x) : A.U κ s t (x s) = x t :=
  (A.U_solves κ s (x s)).unique h isOpen_univ convex_univ
    (mem_univ s) (by rw [A.U_self]; rfl) (mem_univ t)

theorem U_cocycle (x : E) : A.U κ t u (A.U κ s t x) = A.U κ s u x :=
  A.U_unique κ t u (A.U_solves κ s x)

theorem U_inverse (x : E) : A.U κ t s (A.U κ s t x) = x := by
  rw [A.U_cocycle,A.U_self]
  rfl

theorem U_norm (x : E) : ‖A.U κ s t x‖ = ‖x‖ := by
  have h := (A.U_solves κ s x).norm_eq isOpen_univ convex_univ (mem_univ s) (mem_univ t)
  simpa only [U_self,ContinuousLinearMap.one_apply] using h

theorem U_norm_le : ‖A.U κ s t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [U_norm,one_mul]

def evolve : E ≃ₗᵢ[ℂ] E where
  toLinearMap := (A.U κ s t).toLinearMap
  invFun := A.U κ t s
  left_inv := A.U_inverse κ s t
  right_inv := A.U_inverse κ t s
  norm_map' := A.U_norm κ s t

theorem evolve_apply (x : E) : A.evolve κ s t x = A.U κ s t x := rfl

theorem evolve_self (x : E) : A.evolve κ s s x = x := by rw [evolve_apply,U_self]; rfl

theorem cocycle (x : E) : A.evolve κ t u (A.evolve κ s t x) = A.evolve κ s u x :=
  A.U_cocycle κ s t u x

theorem evolve_symm : (A.evolve κ s t).symm = A.evolve κ t s :=
  LinearIsometryEquiv.ext fun _ => rfl

theorem evolve_derivative (x : E) :
    HasDerivAt (fun r => A.evolve κ s r x)
      ((-Complex.I * (κ : ℂ)) • A.H t (A.evolve κ s t x)) t :=
  A.U_solves κ s x t (mem_univ _)

theorem schrodinger (x : E) :
    Complex.I • deriv (fun r => A.evolve κ s r x) t = (κ : ℂ) • A.H t (A.evolve κ s t x) := by
  rw [(A.evolve_derivative κ s t x).deriv]
  exact A.generator_equation κ t _

theorem solves_iff {x : ℝ → E} :
    A.Solves κ univ x ↔ ∀ t, A.evolve κ s t (x s) = x t := by
  refine ⟨fun h t => A.U_unique κ s t h,fun h => ?_⟩
  have he : (fun t => A.U κ s t (x s)) = x := funext h
  exact he ▸ A.U_solves κ s (x s)

theorem U_adjoint : (A.U κ s t).adjoint = A.U κ t s := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  have h := (A.evolve κ s t).inner_map_map y (A.U κ t s x)
  rw [evolve_apply,evolve_apply,U_inverse] at h
  exact h

#print axioms U_derivative
#print axioms cocycle
#print axioms U_adjoint
#print axioms schrodinger
#print axioms solves_iff

end Path
end ADM.Quantum.TorusUnitary

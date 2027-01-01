import ParityCayleyDerivative
import ParityCayleyUnique

/-!
# Parity and the Cayley transform of an unbounded operator

The input is a dense symmetric partial operator reversing a unitary grading.
The result supplies a concrete parity-preserving self-adjoint extension, a
sharp uniqueness test, and rational unitaries whose strong tangent at zero
recovers its entire graph. The parameter of the rational family is a Cayley
scale and no group law is assumed.
-/
noncomputable section
namespace ParityCayley
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1250000
variable {A : LinearPMap ℂ E E} {P : E ≃ₗᵢ[ℂ] E}

variable [CompleteSpace E]

theorem exists_extension (h : Data A P) :
    ∃ T : LinearPMap ℂ E E, A ≤ T ∧ IsSelfAdjoint T ∧
      ∀ x : T.domain, (P x.val, -(P (T x))) ∈ T.graph :=
  ⟨h.op, h.extends_operator, h.selfAdjoint, h.parity⟩

theorem two_extensions (h : Data A P)
    (hd : ¬DenseRange (fun x : A.domain => x.val - Complex.I • A x)) :
    ∃ S T : LinearPMap ℂ E E, S ≠ T ∧ A ≤ S ∧ A ≤ T ∧ IsSelfAdjoint S ∧ IsSelfAdjoint T ∧
      (∀ x : S.domain, (P x.val, -(P (S x))) ∈ S.graph) ∧
      (∀ x : T.domain, (P x.val, -(P (T x))) ∈ T.graph) := by
  have hne : ¬DenseRange (input A 1) := by
    intro he
    apply hd
    have hf : (fun x : A.domain => x.val - Complex.I • A x) = input A 1 := by
      funext x
      rw [input_apply, z_one]
    rw [hf]
    exact he
  exact ⟨h.op, h.flip.op, h.distinct hne, h.extends_operator, h.flip.extends_operator,
    h.selfAdjoint, h.flip.selfAdjoint, h.parity, h.flip_parity⟩

#print axioms exists_extension
#print axioms two_extensions
#print axioms Data.continuous
#print axioms Data.derivative_iff
end ParityCayley

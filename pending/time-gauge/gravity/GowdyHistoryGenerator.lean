import GowdyHistoryAction
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! # The generator of a differentiable unitary evolution at one reading -/
noncomputable section
namespace ADM.Gowdy.History.Dynamics
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open scoped InnerProductSpace ComplexConjugate
open Set
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (D : Dynamics E) (a : ℝ) (M : Submodule ℂ E)

def StrongDomain : Prop := ∀ x ∈ M, DifferentiableAt ℝ (fun t => D.U a t x) a

def generatorMap (h : D.StrongDomain a M) : M →ₗ[ℂ] E where
  toFun x := Complex.I • deriv (fun t => D.U a t x) a
  map_add' x y := by
    simp only [Submodule.coe_add,map_add]
    rw [((h x x.property).hasDerivAt.fun_add (h y y.property).hasDerivAt).deriv,smul_add]
  map_smul' c x := by
    simp only [Submodule.coe_smul_of_tower,map_smul,RingHom.id_apply]
    rw [((h x x.property).hasDerivAt.fun_const_smul c).deriv,smul_comm]

def generator (h : D.StrongDomain a M) : LinearPMap ℂ E E := ⟨M,D.generatorMap a M h⟩

theorem generator_apply (h : D.StrongDomain a M) (x : M) :
    D.generator a M h x = Complex.I • deriv (fun t => D.U a t x.val) a := rfl

theorem generator_equation (h : D.StrongDomain a M) (x : M) :
    HasDerivAt (fun t => D.U a t x.val) ((-Complex.I) • D.generator a M h x) a := by
  rw [generator_apply,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
  exact (h x x.property).hasDerivAt

theorem generator_symmetric (h : D.StrongDomain a M) :
    (D.generator a M h).IsFormalAdjoint (D.generator a M h) := by
  intro x y
  have hx : x.val ∈ M := x.property
  have hy : y.val ∈ M := y.property
  have hv := (h x hx).hasDerivAt.inner ℂ (h y hy).hasDerivAt
  have he : (fun t => ⟪D.U a t x.val,D.U a t y.val⟫_ℂ) = fun _ => ⟪x.val,y.val⟫_ℂ :=
    funext fun _ => LinearIsometryEquiv.inner_map_map _ _ _
  rw [he] at hv
  have hz := hv.unique (hasDerivAt_const _ _)
  rw [D.self,D.self] at hz
  change ⟪D.generator a M h (x : M),y.val⟫_ℂ = ⟪x.val,D.generator a M h (y : M)⟫_ℂ
  rw [generator_apply,generator_apply,inner_smul_left,inner_smul_right,
    Complex.conj_I,neg_mul,eq_neg_of_add_eq_zero_left hz,mul_neg]

variable [CompleteSpace E]

theorem generator_closable (h : D.StrongDomain a M) (hm : Dense (M : Set E)) :
    (D.generator a M h).IsClosable := by
  have hd : Dense ((D.generator a M h).domain : Set E) := hm
  exact (LinearPMap.adjoint_isClosed hd).isClosable.leIsClosable
    ((D.generator_symmetric a M h).le_adjoint hd)

#print axioms StrongDomain
#print axioms generatorMap
#print axioms generator
#print axioms generator_apply
#print axioms generator_equation
#print axioms generator_symmetric
#print axioms generator_closable

end ADM.Gowdy.History.Dynamics

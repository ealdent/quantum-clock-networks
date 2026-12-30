import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! A six-tick orbit on four complex coordinates. The endpoints have a
common ray, and the two intermediate readings behave differently on it. -/
namespace ModularTime.Chirality
open Matrix
open scoped ComplexConjugate
noncomputable section
abbrev M := Matrix (Fin 4) (Fin 4) ℂ

def U : M := !![1,0,0,0; 0,0,0,-1; 0,1,0,0; 0,0,1,0]
def A : M := !![1/2,1/2,0,0; 1/2,1/2,0,0; 0,0,1,0; 0,0,0,0]
def B : M := !![1/2,0,1/2,0; 0,0,0,0; 1/2,0,1/2,0; 0,0,0,1]
def C : M := !![1/2,0,0,1/2; 0,1,0,0; 0,0,0,0; 1/2,0,0,1/2]
def D : M := !![1/2,-1/2,0,0; -1/2,1/2,0,0; 0,0,1,0; 0,0,0,0]
def K : M := !![0,0,0,0; 0,0,0,0; 0,0,1,0; 0,0,0,0]
def halfRay : M := !![0,0,0,0; 0,0,0,0; 0,0,1/2,0; 0,0,0,0]

private theorem third {T : Type*} (x : T) (v : Fin 3 → T) :
    vecCons x v (2:Fin 4) = v 1 := rfl
private theorem fourth {T : Type*} (x : T) (v : Fin 3 → T) :
    vecCons x v (3:Fin 4) = v 2 := rfl
private theorem third' {T : Type*} (x : T) (v : Fin 2 → T) :
    vecCons x v (2:Fin 3) = v 1 := rfl

local macro "matrix4" : tactic => `(tactic|
  (ext i j : 1; fin_cases i <;> fin_cases j <;>
    norm_num [U,A,B,C,D,K,halfRay,Matrix.mul_apply,Fin.sum_univ_four,third,fourth,third',Matrix.one_apply]))

theorem unitary : Uᴴ * U = 1 ∧ U*Uᴴ = 1 := by constructor <;> matrix4
theorem projection : Aᴴ = A ∧ A*A = A ∧ A.trace = 2 := by
  refine ⟨?_,?_,?_⟩
  · matrix4
  · matrix4
  · norm_num [Matrix.trace,Fin.sum_univ_four,third,fourth,third',A]

theorem steps : U*A = B*U ∧ U*B = C*U ∧ U*C = D*U := by
  refine ⟨?_,?_,?_⟩ <;> matrix4

theorem common : D*A = K ∧ A*D = K := by constructor <;> matrix4

theorem answers : K*B*K = halfRay ∧ K*C*K = 0 := by
  constructor <;> matrix4

theorem readings : (A*B*D).trace = 1/2 ∧ (D*C*A).trace = 0 := by
  rw [Matrix.trace_mul_cycle A B D, Matrix.trace_mul_cycle D C A, common.1, common.2]
  constructor <;> norm_num [Matrix.trace,Fin.sum_univ_four,third,fourth,third',Matrix.mul_apply,B,C,K]

end
end ModularTime.Chirality

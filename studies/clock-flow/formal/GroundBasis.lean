import ClockFlow.GroundCharge

/-! Change the register basis, carrying both the projection
and all trial rays along with it. -/
noncomputable section
namespace ClockFlow.GroundRelation
open Matrix Finset Meter Flux
open scoped ComplexConjugate
variable {I L : Type*} [DecidableEq I] [Fintype I] [Fintype L] [DecidableEq L]

def changeReg (I : Type*) [DecidableEq I] (R : Obs L) : Obs (L × I) :=
  Matrix.of fun x y => R x.1 y.1 * (1 : Obs I) x.2 y.2

omit [Fintype I] [Fintype L] [DecidableEq L] in
theorem adj_reg (R : Obs L) : (changeReg I R)ᴴ = changeReg I Rᴴ := by
  ext ⟨l,i⟩ ⟨k,j⟩ : 1
  simp [changeReg,one_apply,apply_ite star,eq_comm]

omit [Fintype I] [Fintype L] in
theorem id_reg : changeReg I (1 : Obs L) = 1 := by
  ext ⟨l,i⟩ ⟨k,j⟩ : 1
  by_cases a : i = j <;> simp [changeReg,one_apply,a]

omit [DecidableEq L] in
theorem compose_reg (R S : Obs L) :
    changeReg I R * changeReg I S = changeReg I (R*S) := by
  ext ⟨l,i⟩ ⟨k,j⟩ : 1
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp [changeReg,one_apply,Matrix.mul_apply,mul_ite,ite_mul,sum_ite_irrel]

theorem unitary_reg {R : Obs L} (r : Reversible R) : Reversible (changeReg I R) := by
  simp only [Reversible,adj_reg,compose_reg,r.1,r.2,id_reg,and_self]

omit [DecidableEq L] in
theorem move_port (R : Obs L) (v : L → ℂ) :
    port I (R *ᵥ v) = changeReg I R * port I v := by
  ext ⟨l,i⟩ j : 1
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp [changeReg,port,one_apply,Matrix.mulVec,dotProduct,mul_ite,ite_mul,sum_ite_irrel]

omit [DecidableEq I] [Fintype I] in
theorem invariant {R : Obs L} (r : Reversible R) (v w : L → ℂ) :
    bracket (R *ᵥ v) (R *ᵥ w) = bracket v w := by
  change star (R *ᵥ v) ⬝ᵥ (R *ᵥ w) = star v ⬝ᵥ w
  rw [star_mulVec,dotProduct_mulVec,vecMul_vecMul,r.1,vecMul_one]

variable {R : Obs L}

theorem move_mass (r : Reversible R) (G : Obs (L × I)) (v : L → ℂ) :
    mass (changeReg I R * G * (changeReg I R)ᴴ) (port I (R *ᵥ v)) = mass G (port I v) := by
  have a := (unitary_reg (I:=I) r).1
  rw [move_port,mass,conjTranspose_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (changeReg I R)ᴴ (changeReg I R),a,Matrix.mul_one,
    Matrix.mul_assoc _ _ (_ * _),← Matrix.mul_assoc (changeReg I R)ᴴ,a,Matrix.one_mul,mass]

end ClockFlow.GroundRelation

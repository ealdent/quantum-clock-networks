import ClockFlow.RelativeCode

/-! A unitary extends by identity outside the sector. Every
operator supported there conserves each charge annihilating it. -/
noncomputable section
namespace ClockFlow.RelativeCode
open Matrix Finset Meter Flux GroundRelation
open scoped ComplexOrder ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {T : Matrix J I ℂ} {A B : Obs I} {P Q : Obs J}

def outside (T : Matrix J I ℂ) : Obs J := 1 - side T
def extend (T : Matrix J I ℂ) (A : Obs I) : Obs J := onlySide T A + outside T

omit [DecidableEq I] [Fintype J] in
theorem outside_adj (T : Matrix J I ℂ) : (outside T)ᴴ = outside T := by
  simp [outside,side]

omit [Fintype J] [DecidableEq J] in
theorem one_side (T : Matrix J I ℂ) : onlySide T 1 = side T := by
  rw [onlySide,side,Matrix.mul_one]

theorem outside_zero (h : Tᴴ*T=1) : outside T * T = 0 := by
  rw [outside,Matrix.sub_mul,Matrix.one_mul,side,Matrix.mul_assoc,h,Matrix.mul_one,sub_self]

theorem extend_apply (h : Tᴴ*T=1) (A : Obs I) : extend T A * T = T*A := by
  rw [extend,Matrix.add_mul,right h,outside_zero h,add_zero]

theorem mult (h : Tᴴ*T=1) (A B : Obs I) :
    extend T A * extend T B = extend T (A*B) := by
  have p : outside T * onlySide T B = 0 := by
    rw [onlySide,← Matrix.mul_assoc,← Matrix.mul_assoc,outside_zero h,
      Matrix.zero_mul,Matrix.zero_mul]
  have q : onlySide T A * outside T = 0 := by
    rw [outside,Matrix.mul_sub,Matrix.mul_one,← one_side,product h,Matrix.mul_one,sub_self]
  have s : outside T * outside T = outside T := (complement (side_ok h)).2
  rw [extend,extend,extend,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,product h,p,q,s,
    add_zero,zero_add]

omit [DecidableEq I] [Fintype J] in
theorem extend_adj (T : Matrix J I ℂ) (A : Obs I) : (extend T A)ᴴ = extend T Aᴴ := by
  rw [extend,extend,conjTranspose_add,outside_adj,embed_adj]

theorem extend_unitary (h : Tᴴ*T=1) (u : Reversible A) : Reversible (extend T A) := by
  have v : extend T 1=1 := by rw [extend,one_side,outside,add_sub_cancel]
  rw [Reversible,extend_adj,mult h,mult h,u.1,u.2,v]
  exact ⟨rfl,rfl⟩

omit [DecidableEq I] [DecidableEq J] in
theorem conserve (q : Q.IsHermitian) (z : Q * T = 0) (A : Obs I) :
    Q * onlySide T A = onlySide T A * Q := by
  have e : Tᴴ * Q = 0 := by
    simpa [q.eq] using congrArg Matrix.conjTranspose z
  rw [onlySide,← Matrix.mul_assoc,← Matrix.mul_assoc,z,Matrix.zero_mul,Matrix.zero_mul,
    Matrix.mul_assoc,e,Matrix.mul_zero]

theorem conserve_rest (q : Q.IsHermitian) (z : Q * T = 0) : Q * outside T = outside T * Q := by
  rw [outside,Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,← one_side,
    conserve q z]

theorem conserve_extension (q : Q.IsHermitian) (z : Q*T=0) (A : Obs I) :
    Q * extend T A = extend T A * Q := by
  rw [extend,Matrix.mul_add,Matrix.add_mul,conserve q z,conserve_rest q z]

end ClockFlow.RelativeCode

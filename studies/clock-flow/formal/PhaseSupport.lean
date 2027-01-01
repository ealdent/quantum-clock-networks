import ClockFlow.PhaseSingle

/-! Only commutation on the occupied space is needed. The spectral split preserves this property. -/
noncomputable section
namespace ClockFlow.PhaseLaw
open Matrix Finset Conserving
open Order (archive stack)
open Tag (complete weight)
open Coherence (superpose rangeTest)
open Answer (dot)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R A U V X : Operator I} {K T : L → Operator I} {z : ℂ}

theorem on_right (u : U ∈ unitary (Operator I)) (c : Commute U R) (i : Values U) :
    part U R i=R*select U i := (calculus_commutes u c _).eq

theorem restrict (u : U ∈ unitary (Operator I)) (c : Commute U R)
    (i : Values U) (h : X*R=0) : X*part U R i=0 := by
  rw [on_right u c,← Matrix.mul_assoc,h,Matrix.zero_mul]

theorem refines (u : U ∈ unitary (Operator I)) (c : Commute U R)
    (i : Values U) (h : V*U*R=U*V*R) (v : Commute V R) : Commute V (part U R i) := by
  have t : Commute U (V*R) := by
    rw [Commute,SemiconjBy,← Matrix.mul_assoc,← h,Matrix.mul_assoc V U,c.eq,Matrix.mul_assoc]
  have g : Commute (select U i) (V*R) := calculus_commutes u t _
  rw [Commute,SemiconjBy,on_right u c,← Matrix.mul_assoc,← g.eq,v.eq,← Matrix.mul_assoc]
  rw [show select U i*R=R*select U i from on_right u c i]

theorem charge (u : U ∈ unitary (Operator I)) (r : Commute A R)
    (c : Commute A U) (i : Values U) : Commute A (part U R i) :=
  ((calculus_commutes u c.symm _).symm).mul_right r

theorem inherited {w : ℂ} (x : ∀ B, B*R=0 → B*X=0) (e : A*R=w • R) :
    A*X=w • X := by
  have b : (A-w • (1:Operator I))*R=0 := by
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,e,sub_self]
  have h := x _ b
  rwa [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,sub_eq_zero] at h

end ClockFlow.PhaseLaw

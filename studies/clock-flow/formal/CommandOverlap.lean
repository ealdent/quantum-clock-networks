import ClockFlow.CommandRecord

/-! All equal-weight sums have the same record overlap in every joint sharp account. -/
noncomputable section
namespace ClockFlow.Commands
open Matrix Finset Conserving
open Order (archive archive_density)
open Tag (ket state complete balance)
open Partition (Sharp)
open Unseen (forget scalarQuiet small)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L D G : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {R A U V : Operator I} {S : Operator J}
  {K T : L → Operator I} {F : G → L → Operator I} {C : G → L → Operator J}
  {Y : Operator (I × J)} {P : G → L → Operator (I × J)}

omit [DecidableEq I] in
theorem expand (V U R : Operator I) :
    trace ((U-V)*R*(U-V)ᴴ)=
      (trace (U*R*Uᴴ)-trace (U*R*Vᴴ))-(trace (V*R*Uᴴ)-trace (V*R*Vᴴ)) := by
  simp only [Matrix.sub_mul,conjTranspose_sub,Matrix.mul_sub,trace_sub]
  ring

theorem agrees (r : 0≤R) (e : trace ((U-V)*R*(U-V)ᴴ)=0) : U*R=V*R := by
  have a : Tag.weight ((U-V)*CFC.sqrt R)=0 := by
    rw [Tag.weight,trace_mul_comm,conjTranspose_mul,← Matrix.mul_assoc,
      Matrix.mul_assoc (U-V),Repeat.root_gram r,e,Complex.zero_re]
  rwa [Tag.weight_zero,Repeat.gram_kernel,Repeat.root_gram r,Matrix.sub_mul,sub_eq_zero] at a

omit [DecidableEq L] in
theorem necessary (r : 0≤R) (c : ∀ s, Sharp (C s)) (q : records C S F R) :
    consistent F R := by
  refine ⟨labels c q,fun s t => agrees r ?_⟩
  rw [expand,unresolved c q,unresolved c q,unresolved c q,unresolved c q,sub_self]

omit [DecidableEq L] in
theorem same (r : 0≤R) (e : total K*R=total T*R) :
    ∑ i, small K R i=∑ i, small T R i := by
  have m := sub_eq_zero.mpr e
  rw [← Matrix.sub_mul,← Repeat.root_gram r,← Repeat.gram_kernel,Matrix.sub_mul,sub_eq_zero] at m
  simp only [small,← Matrix.sum_mul]
  exact m

end ClockFlow.Commands

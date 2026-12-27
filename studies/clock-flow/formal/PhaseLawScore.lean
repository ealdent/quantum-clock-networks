import ClockFlow.PhaseLawInner

/-! The projection probability measures exactly the deviation from action by a scalar phase on the occupied source. -/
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

omit [DecidableEq L] in
omit [DecidableEq I] in
theorem square (K T : L → Operator I) (M : Operator I) :
    dot (archive K (M*Mᴴ)) (rangeTest T)=weight ((stack T)ᴴ*stack K*M) := by
  have h : dot (archive K (M*Mᴴ)) (rangeTest T)=
      (trace (Mᴴ * ((stack K)ᴴ * (rangeTest T) * stack K) * M)).re := by
    rw [Coherence.compress,dot,Matrix.mul_assoc M Mᴴ,trace_mul_comm M]
  rw [h,rangeTest,weight,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

omit [DecidableEq L] in
theorem score (k : complete K) (t : complete T) (u : U ∈ unitary (Operator I))
    (r : 0≤R) (V : Operator I) :
    dot (archive (through K T V) R) (reject K T U)=weight ((U-V)*CFC.sqrt R)/4 := by
  conv_lhs => rw [← Repeat.root_gram r]
  rw [reject,square,columns k t u]

omit [DecidableEq L] in
theorem zero (k : complete K) (t : complete T) (u : U ∈ unitary (Operator I))
    (r : 0≤R) : dot (archive (through K T U) R) (reject K T U)=0 := by
  rw [score k t u r,sub_self,Matrix.zero_mul,Tag.weight_zero.mpr rfl,zero_div]

omit [DecidableEq L] in
theorem phase (k : complete K) (t : complete T) (u : U ∈ unitary (Operator I))
    (r : 0≤R) (z : ℂ) :
    dot (archive (scalar K T z) R) (reject K T U)=0 ↔ U*R=z • R := by
  rw [scalar_as,score k t u r,div_eq_zero_iff,or_iff_left (by norm_num),Tag.weight_zero,
    Repeat.gram_kernel,Repeat.root_gram r,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,
    sub_eq_zero]

end ClockFlow.PhaseLaw

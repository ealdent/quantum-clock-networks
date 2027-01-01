import ClockFlow.PairedJoint

/-! Compression for unequal records factors into cross-products of
branch amplitudes. Orthogonal ranges kill this on arbitrary joint inputs. -/
noncomputable section
namespace ClockFlow.Paired
open Matrix Finset Conserving Order
open Answer (dot dot_symm)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R S A B P Q U : Operator I} {K T C W : L → Operator I} {H : D → Operator I}

def separate (K : L → Operator I) := ∀ a b, a≠b → (K a)ᴴ*K b=0

omit [DecidableEq I] [Fintype L] [DecidableEq L] in
theorem factor (K : L → Operator I) (a b : L) (p q s t : I) :
    ∑ i, ∑ j, star (K a i p*K b j q)*(K a j s*K b i t)=
      ((K a)ᴴ*K b) p t * ((K b)ᴴ*K a) q s := by
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [conjTranspose_apply,conjTranspose_apply,StarMul.star_mul]
  ring

theorem gated (K : L → Operator I) (x : Pair I L) (s t : I) :
    ((gate systems different : Operator (Pair I L))*two K) x (s,t)=
    if different x then two K (systems x) (s,t) else 0 := by
  by_cases b : different x <;> simp [gate,Matrix.mul_apply,ite_mul,b]

theorem compress_swap (k : separate K) :
    (two K)ᴴ*(gate systems different : Operator (Pair I L))*two K=(0:Operator (I × I)) := by
  ext ⟨p,q⟩ ⟨s,t⟩ : 1
  rw [Matrix.mul_assoc,Matrix.mul_apply,zero_apply]
  simp only [conjTranspose_apply,gated,Fintype.sum_prod_type,different,systems]
  rw [arrange]
  apply sum_eq_zero
  intro a _
  apply sum_eq_zero
  intro b _
  by_cases h : a≠b
  · simp only [if_pos h]
    have z := factor K a b p q s t
    rw [k a b h,zero_apply,zero_mul] at z
    simpa only [two,kroneckerMap_apply,stack,of_apply,StarMul.star_mul,mul_comm,starRingEnd_apply]
      using z
  simp [h]

theorem arbitrary_input {T : Operator (I × I)} (a : Tag.complete K)
    (k : separate K) (t : GroundRelation.density T) :
    dot (pairRecord K T) (memory I L)=1/2 := by
  rw [memory,sign_dot (joint_density a t),joint_read,compress_swap k,dot,Matrix.mul_zero,
    trace_zero,Complex.zero_re,zero_div,add_zero]

omit [DecidableEq L] in
theorem sharp_separates (c : Partition.Sharp C) : separate C := by
  intro a b n
  rw [show (C a)ᴴ=C a from (c.sharp a).isSelfAdjoint,c.orth a b n]

theorem correlated_null {T : Operator (I × I)} (c : Partition.Sharp C)
    (t : GroundRelation.density T) :
    dot (pairRecord C T) (memory I L)=1/2 :=
  arbitrary_input c.complete (sharp_separates c) t

end ClockFlow.Paired

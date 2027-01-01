import ClockFlow.TagChannel

/-! The coefficient convention agrees with the ordinary tensor
product, using the transpose of the right-acting matrix on the reference. -/
noncomputable section
namespace ClockFlow.Tag
open Matrix Finset
open Conserving
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
  {M N : Matrix I J ℂ} {A B C X Y U V P F : Operator I}
  {Q G : Operator J} {K : L → Operator I}

def ket (M : Matrix I J ℂ) : Matrix (I × J) Unit ℂ :=
  Matrix.of fun x _ => M x.1 x.2

def state (M : Matrix I J ℂ) := ket M*(ket M)ᴴ

theorem ket_product (A : Operator I) (B : Operator J) (M : Matrix I J ℂ) :
    (A ⊗ₖ Bᵀ)*ket M=ket (A*M*B) := by
  ext ⟨i,j⟩ a : 1
  simp only [ket,Matrix.mul_apply,of_apply,kroneckerMap_apply,Matrix.transpose_apply,
    Fintype.sum_prod_type,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem ket_weight (M : Matrix I J ℂ) : weight (ket M)=weight M := by
  simp [weight_sum,Fintype.sum_prod_type,ket]

theorem state_trace (M : Matrix I J ℂ) : trace (state M)=(weight M:ℂ) := by
  rw [state,trace_mul_comm,← weight_cast,ket_weight]

theorem state_density (s : weight M=1) : GroundRelation.density (state M) :=
  ⟨posSemidef_self_mul_conjTranspose _,by rw [state_trace,s,Complex.ofReal_one]⟩

theorem local_product (A : Operator I) (B : Operator J) (M : Matrix I J ℂ) :
    channel (A ⊗ₖ Bᵀ) (state M) = state (A*M*B) := by
  rw [channel,state,state,← ket_product,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem product_born (A : Operator I) (B : Operator J) (M : Matrix I J ℂ) :
    (trace (channel (A ⊗ₖ Bᵀ) (state M))).re=weight (A*M*B) := by
  rw [local_product,state_trace,Complex.ofReal_re]

theorem transpose_projection (h : IsStarProjection Q) : IsStarProjection Qᵀ := by
  have k := congrArg Matrix.transpose (show Q*Q=Q from h.isIdempotentElem)
  have m := congrArg Matrix.transpose (show Qᴴ=Q from h.isSelfAdjoint)
  rw [Matrix.transpose_mul] at k
  exact ⟨k,m⟩

end ClockFlow.Tag

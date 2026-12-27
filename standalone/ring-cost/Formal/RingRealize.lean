import Formal.QuantumMatching
import Formal.RingGram

/-!
Realizing a positive effect split from *any* accumulated operator A.
The next local maps produce the canonical square roots of the child
effects. A final orthogonal projector completes the instrument on the
unreached space, with zero probability for every original input.
-/
noncomputable section
namespace RingRealize
open Matrix RingGram
open QuantumMatching (pinv pinv_id pinv_hermitian)
open scoped ComplexOrder MatrixOrder

variable {D K I : Type} [Fintype D] [Fintype K] [DecidableEq K] [Fintype I]
    (A : Matrix D K ℂ) {F : I → Mat K}

def inverse := pinv (gram A) * Aᴴ
def post (P : Mat K) := CFC.sqrt P * inverse A
def complement [DecidableEq D] := 1 - A * inverse A

theorem root_gram {P : Mat K} (h : P.PosSemidef) : gram (CFC.sqrt P) = P := by
  have d : (CFC.sqrt P).IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  rw [gram,d.eq,CFC.sqrt_mul_sqrt_self _ h.nonneg]

theorem supported : A * inverse A * A = A := by
  let Q := 1 - inverse A * A
  have h : gram A * Q = 0 := by
    have herm : (gram A).IsHermitian := (posSemidef_conjTranspose_mul_self A).isHermitian
    have eq : inverse A * A = pinv (gram A) * gram A := by rw [inverse,Matrix.mul_assoc]; rfl
    rw [show Q = 1 - inverse A * A from rfl,eq,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,pinv_id herm,sub_self]
  have d : A * Q = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ A Q]
    change Qᴴ * (gram A * Q) = _
    rw [h,Matrix.mul_zero]
  unfold Q at d
  rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,sub_eq_zero] at d
  exact d.symm

theorem step (ok : ∀ i, (F i).PosSemidef) (total : ∑ i, F i = gram A) (i : I) :
    post A (F i) * A = CFC.sqrt (F i) := by
  let Q := 1 - inverse A * A
  have aq : A * Q = 0 := by rw [show Q = 1 - inverse A * A from rfl,Matrix.mul_sub,Matrix.mul_one,
    ← Matrix.mul_assoc,supported,sub_self]
  have z : ∑ j, Qᴴ * F j * Q = 0 := by
    rw [← Matrix.sum_mul,← Matrix.mul_sum,total,gram]
    simp only [Matrix.mul_assoc,aq,Matrix.mul_zero]
  have k := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => ((ok j).conjTranspose_mul_mul_same Q).nonneg)).mp z i (Finset.mem_univ i)
  have h : CFC.sqrt (F i) * Q = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (CFC.sqrt (F i))ᴴ _ Q]
    change Qᴴ * (gram (CFC.sqrt (F i)) * Q) = 0
    rw [root_gram (ok i),← Matrix.mul_assoc]
    exact k
  unfold Q at h
  rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,sub_eq_zero] at h
  exact h.symm

theorem projection : (A * inverse A).IsHermitian := by
  unfold inverse
  rw [← Matrix.mul_assoc]
  unfold IsHermitian
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    (pinv_hermitian (gram A)).eq,Matrix.mul_assoc]

theorem sum_post (ok : ∀ i, (F i).PosSemidef) (total : ∑ i, F i = gram A) :
    ∑ i, gram (post A (F i)) = A * inverse A := by
  have d (i : I) : gram (post A (F i)) = (inverse A)ᴴ * F i * inverse A := by
    rw [post,gram,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (CFC.sqrt (F i))ᴴ]
    change (inverse A)ᴴ * (gram (CFC.sqrt (F i)) * inverse A) = _
    rw [root_gram (ok i),Matrix.mul_assoc]
  simp only [d,← Matrix.sum_mul,← Matrix.mul_sum,total]
  rw [gram,← Matrix.mul_assoc,← conjTranspose_mul,(projection A).eq,supported]

theorem complete [DecidableEq D] (ok : ∀ i, (F i).PosSemidef) (total : ∑ i, F i = gram A) :
    (∑ i, gram (post A (F i))) + gram (complement A) = 1 ∧ complement A * A = 0 := by
  rw [sum_post A ok total,complement,gram,conjTranspose_sub,conjTranspose_one,(projection A).eq]
  have eq : A * inverse A * (A * inverse A) = A * inverse A := by
    rw [← Matrix.mul_assoc,supported]
  constructor
  · rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,eq,sub_self,sub_zero,add_sub_cancel]
  · rw [Matrix.sub_mul,Matrix.one_mul,supported,sub_self]

end RingRealize

import SplitReduce

/-! # Single contractions can be checked after summing each density -/
noncomputable section
namespace ADM.Split
open SplitLimit SplitWick Finset
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {ι α κ A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}

variable {σ : ι → ι → ℝ} {F : Family ι A} {P Q R : Block ι}

/-- The contribution with one cross contraction, including its factor of i. -/
def first (F : Family ι A) (P Q : Block ι) :=
  ∑ i ∈ P.terms, ∑ j ∈ Q.terms, ((P.c i:ℂ) * (Q.c j:ℂ)) • F.single (P.w i) (Q.w j)

theorem first_eq (h : CCR σ F) (P Q : Block ι) :
    Complex.I • (bracket σ P Q).wick F = first F P Q := by
  simp only [bracket,Block.wick_collect,Block.wick_scale,Finset.smul_sum,first,Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_comm,wick_reduce h]

theorem first_flip (F : Family ι A) (P Q : Block ι) :
    first F P Q = -first F Q P := by
  unfold first
  rw [Finset.sum_comm]
  simp only [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [F.single_flip,mul_comm,smul_neg]

def Exact (F : Family ι A) (P Q : Block ι) :=
  P.wick F * Q.wick F - Q.wick F * P.wick F = first F P Q

theorem Exact.result (h : Exact F P Q) (hc : CCR σ F) :
    P.wick F * Q.wick F - Q.wick F * P.wick F = Complex.I • (bracket σ P Q).wick F :=
  h.trans (first_eq hc _ _).symm

theorem Exact.symm (h : Exact F P Q) : Exact F Q P := by
  rw [Exact,first_flip,←h,neg_sub]

theorem exact_self (F : Family ι A) (P : Block ι) : Exact F P P := by
  rw [Exact,sub_self]
  have h := first_flip F P P
  have e : (2:ℂ) • first F P P = 0 := by
    rw [two_smul]
    exact (congrArg (first F P P + ·) h).trans (add_neg_cancel _)
  exact ((smul_eq_zero.mp e).resolve_left (by norm_num)).symm

theorem exact_words {p q : List ι → Prop} (hp : P.On p) (hq : Q.On q)
    (h : ∀ l m, p l → q m → F.Exact l m) : Exact F P Q := by
  unfold Exact first Block.wick
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h₁ : P.c i = 0
  · simp [h₁]
  by_cases h₂ : Q.c j = 0
  · simp [h₂]
  rw [← h _ _ (hp i hi h₁) (hq j hj h₂),smul_mul_assoc,mul_smul_comm,smul_mul_assoc,
    mul_smul_comm,smul_smul,smul_smul,mul_comm (Q.c j:ℂ),smul_sub]

theorem Exact.plus (hp : Exact F P R) (hq : Exact F Q R) : Exact F (P.plus Q) R := by
  have he : first F (P.plus Q) R = first F P R + first F Q R := by
    simp [first,Block.plus,Finset.sum_disjSum]
  rw [Exact,Block.wick_plus,add_mul,mul_add,he,←hp,←hq]
  abel

theorem Exact.sum_right (hp : Exact F R P) (hq : Exact F R Q) : Exact F R (P.plus Q) :=
  (hp.symm.plus hq.symm).symm

theorem Exact.scale (a : ℝ) (h : Exact F P Q) : Exact F (P.scale a) Q := by
  have he : first F (P.scale a) Q = (a:ℂ) • first F P Q := by
    simp [first,Block.scale,Finset.smul_sum,mul_assoc,smul_smul]
  rw [Exact,Block.wick_scale,smul_mul_assoc,mul_smul_comm,←smul_sub,h,he]

theorem exact_collect (S : Finset α) {f : α → Block ι} (h : ∀ i ∈ S, Exact F (f i) Q) :
    Exact F (Block.collect S f) Q := by
  have he : first F (Block.collect S f) Q = ∑ i ∈ S, first F (f i) Q := by
    simp only [first,Block.collect,Finset.sum_sigma]
  rw [Exact,Block.wick_collect,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,he]
  exact Finset.sum_congr rfl h

#print axioms first_eq
#print axioms first_flip
#print axioms Exact.result
#print axioms Exact.symm
#print axioms exact_self
#print axioms exact_words
#print axioms Exact.plus
#print axioms Exact.sum_right
#print axioms Exact.scale
#print axioms exact_collect

end ADM.Split

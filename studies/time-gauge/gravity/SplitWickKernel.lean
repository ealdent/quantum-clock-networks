import SplitWickAdjoint

/-! # A finite polynomial kernel for occupation matrix elements

Use independent left and right variables. Only finitely many terms of
the exponential kernel can reach a fixed left occupation.
-/
noncomputable section
namespace ADM.SplitWick.Grid
open MvPolynomial Finsupp
open scoped ComplexConjugate
set_option maxHeartbeats 650000
variable {σ : Type}

abbrev BiPoly (σ : Type) := MvPolynomial (σ ⊕ σ) ℂ

def number (n : σ →₀ ℕ) : MvPolynomial σ ℂ := monomial n 1

theorem partial_number (n : σ →₀ ℕ) (i : σ) :
    pderiv i (number n) = (n i:ℂ) • number (n - single i 1) := by
  rw [number,number,pderiv_monomial,smul_monomial,smul_eq_mul,one_mul,mul_one]

theorem number_gram [DecidableEq σ] (n m : σ →₀ ℕ) :
    gram (number n) (number m) = if m = n then (weight n:ℂ) else 0 := by
  rw [number,number,gram_monomial,coeff_monomial]
  split <;> simp

/-- Even with infinitely many modes, only finitely many exponents
are bounded by n. Use a finite product indexed by the support of n. -/
theorem below_finite (n : σ →₀ ℕ) : Set.Finite {u : σ →₀ ℕ | u ≤ n} := by
  classical
  let restrict : {u : σ →₀ ℕ // u ≤ n} → (i : n.support) → Fin (n i + 1) :=
    fun u i => ⟨u.val i,Nat.lt_succ_of_le (u.property i)⟩
  have hi : Function.Injective restrict := by
    intro u v he
    apply Subtype.ext
    apply Finsupp.ext
    intro i
    by_cases h : i ∈ n.support
    · exact congrArg Fin.val (congrFun he ⟨i,h⟩)
    have hz := Finsupp.notMem_support_iff.mp h
    exact (Nat.eq_zero_of_le_zero ((u.property i).trans_eq hz)).trans
      (Nat.eq_zero_of_le_zero ((v.property i).trans_eq hz)).symm
  exact Finite.of_injective restrict hi

def kernel (S : Finset (σ →₀ ℕ)) : BiPoly σ :=
  ∑ k ∈ S, monomial (k.sumElim k) (weight k : ℂ)⁻¹

def read (n m : σ →₀ ℕ) (P : BiPoly σ) : ℂ :=
  (weight n:ℂ) * (weight m:ℂ) * coeff (n.sumElim m) P

theorem read_add (n m : σ →₀ ℕ) (P Q : BiPoly σ) :
    read n m (P+Q) = read n m P + read n m Q := by rw [read,read,read,coeff_add,mul_add]

theorem read_smul (n m : σ →₀ ℕ) (P : BiPoly σ) (c : ℂ) :
    read n m (c • P) = c * read n m P := by
  rw [read,read,coeff_smul,smul_eq_mul,mul_left_comm]

private theorem weight_down (n : σ →₀ ℕ) (i : σ) (h : n i ≠ 0) :
    (weight n:ℂ) = (n i:ℂ) * (weight (n - single i 1):ℂ) := by
  have he := weight_succ (n - single i 1) i
  rw [sub_add_single_one_cancel h] at he
  have hn : (n - single i 1 : σ →₀ ℕ) i + 1 = n i := by
    have ht := DFunLike.congr_fun (sub_add_single_one_cancel h) i
    simpa using ht
  rw [←Nat.cast_one (R:=ℝ),←Nat.cast_add,hn] at he
  rw [he]
  push_cast
  rfl

private theorem left_down (n m : σ →₀ ℕ) (i : σ) :
    n.sumElim m - single (Sum.inl i) 1 = (n - single i 1).sumElim m := by
  classical
  ext j
  cases j <;> simp [Finsupp.single_apply]

private theorem right_down (n m : σ →₀ ℕ) (i : σ) :
    n.sumElim m - single (Sum.inr i) 1 = n.sumElim (m - single i 1) := by
  classical
  ext j
  cases j <;> simp [Finsupp.single_apply]

theorem read_left (n m : σ →₀ ℕ) (i : σ) (P : BiPoly σ) :
    read n m (X (Sum.inl i) * P) = (n i:ℂ) * read (n - single i 1) m P := by
  classical
  simp only [read,coeff_X_mul',Finsupp.mem_support_iff,sumElim_inl]
  by_cases h : n i = 0
  · simp [h]
  rw [if_pos h,left_down,weight_down n i h]
  ring

theorem read_right (n m : σ →₀ ℕ) (i : σ) (P : BiPoly σ) :
    read n m (X (Sum.inr i) * P) = (m i:ℂ) * read n (m - single i 1) P := by
  classical
  simp only [read,coeff_X_mul',Finsupp.mem_support_iff,sumElim_inr]
  by_cases h : m i = 0
  · simp [h]
  rw [if_pos h,right_down,weight_down m i h]
  ring

theorem read_kernel (n m : σ →₀ ℕ) (S : Finset (σ →₀ ℕ)) (h : n ∈ S) :
    read n m (kernel S) = gram (number n) (number m) := by
  classical
  rw [read,kernel,coeff_sum,Finset.sum_eq_single_of_mem n h]
  · rw [coeff_monomial,number_gram]
    by_cases hm : m = n
    · subst m
      rw [if_pos rfl,if_pos rfl]
      have hn : (weight n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (weight_pos n).ne'
      field_simp
    have he : n.sumElim n ≠ n.sumElim m := by
      intro hh
      apply hm
      exact Finsupp.ext fun i => (DFunLike.congr_fun hh (Sum.inr i)).symm
    rw [if_neg he,if_neg hm,mul_zero]
  intro k _ hk
  rw [coeff_monomial,if_neg]
  intro he
  apply hk
  exact Finsupp.ext fun i => DFunLike.congr_fun he (Sum.inl i)

#print axioms partial_number
#print axioms number_gram
#print axioms below_finite
#print axioms read_add
#print axioms read_smul
#print axioms read_left
#print axioms read_right
#print axioms read_kernel
end ADM.SplitWick.Grid

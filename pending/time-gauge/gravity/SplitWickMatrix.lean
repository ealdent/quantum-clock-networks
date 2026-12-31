import SplitWickKernel

/-! # Matrix elements from one polynomial on two independent labels -/
noncomputable section
namespace ADM.SplitWick.Grid
open MvPolynomial Finsupp
open scoped ComplexConjugate
set_option maxHeartbeats 600000
variable {σ α κ : Type}

/-- Normalized occupation polynomial. -/
def basis (n : σ →₀ ℕ) := (Real.sqrt (weight n) : ℂ)⁻¹ • number n

theorem basis_gram [DecidableEq σ] (n m : σ →₀ ℕ) :
    gram (basis n) (basis m) = if m = n then 1 else 0 := by
  rw [basis,basis,gram_smul_left,gram_smul_right,map_inv₀,Complex.conj_ofReal,number_gram]
  by_cases h : m = n
  · subst m
    have hs : (Real.sqrt (weight n) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (weight_pos n)).ne'
    have hw : (Real.sqrt (weight n) : ℂ)^2 = (weight n:ℂ) := by
      rw [←Complex.ofReal_pow,Real.sq_sqrt (weight_pos n).le]
    rw [if_pos rfl,if_pos rfl,←hw]
    field_simp
  simp [h]

variable (s : ℝ)

def symbol (a : Label α κ) : BiPoly (α × κ) :=
  raiseCoeff s a • X (Sum.inl (mode a)) + lowerCoeff s a • X (Sum.inr (mode a))

def word (l : List (Label α κ)) : BiPoly (α × κ) := (l.map (symbol s)).prod

variable [DecidableEq α] [DecidableEq κ]

theorem number_cons (a : Label α κ) (l : List (Label α κ)) (n m : (α × κ) →₀ ℕ) :
    gram (number n) ((family α κ s).W (a::l) (number m)) =
      raiseCoeff s a * ((n (mode a):ℂ) *
        gram (number (n-single (mode a) 1)) ((family α κ s).W l (number m))) +
      lowerCoeff s a * ((m (mode a):ℂ) *
        gram (number n) ((family α κ s).W l (number (m-single (mode a) 1)))) := by
  rw [apply_cons,gram_add_right,gram_smul_right,gram_smul_right,←gram_lower,
    partial_number,partial_number,gram_smul_left,map_smul,gram_smul_right,map_natCast]

theorem read_word (l : List (Label α κ)) (n m : (α × κ) →₀ ℕ)
    (S : Finset ((α × κ) →₀ ℕ)) (hs : ∀ k ≤ n, k ∈ S) :
    gram (number n) ((family α κ s).W l (number m)) =
      read n m (word s l * kernel S) := by
  induction l generalizing n m with
  | nil =>
    rw [Family.W_nil,Module.End.one_apply,word,List.map_nil,List.prod_nil,one_mul,
      read_kernel _ _ _ (hs n le_rfl)]
  | cons a l ih =>
    rw [number_cons,ih _ _ (fun k hk => hs k (hk.trans tsub_le_self)),ih n _ hs,word,word,
      List.map_cons,List.prod_cons,mul_assoc (symbol s a),symbol,add_mul,
      smul_mul_assoc,smul_mul_assoc,read_add,read_smul,read_smul,read_left,read_right]

/-- An exact, finite coefficient formula. The left and right variables
are independent, and the kernel depends only on the left occupation. -/
theorem matrix_element (l : List (Label α κ)) (n m : (α × κ) →₀ ℕ) :
    gram (basis n) ((family α κ s).W l (basis m)) =
      (Real.sqrt (weight n) : ℂ) * (Real.sqrt (weight m) : ℂ) *
      coeff (n.sumElim m) (word s l * kernel (below_finite n).toFinset) := by
  have hs : ∀ k ≤ n, k ∈ (below_finite n).toFinset :=
    fun _ hk => (below_finite n).mem_toFinset.mpr hk
  rw [basis,basis,gram_smul_left,map_inv₀,Complex.conj_ofReal,map_smul,gram_smul_right,
    read_word s l n m _ hs,read]
  have hz (r : (α × κ) →₀ ℕ) : (Real.sqrt (weight r) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (weight_pos r)).ne'
  have hw (r : (α × κ) →₀ ℕ) : (Real.sqrt (weight r) : ℂ)^2 = (weight r : ℂ) := by
    rw [←Complex.ofReal_pow,Real.sq_sqrt (weight_pos r).le]
  rw [←hw n,←hw m]
  field_simp [hz]

#print axioms basis_gram
#print axioms number_cons
#print axioms read_word
#print axioms matrix_element
end ADM.SplitWick.Grid

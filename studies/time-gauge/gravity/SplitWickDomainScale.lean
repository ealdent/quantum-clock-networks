import SplitWickLimit

/-! # Extract degree ten by uniform field dilation -/
noncomputable section
namespace ADM.SplitWick.Domain
open MvPolynomial Grid Wave
set_option maxHeartbeats 750000
variable {σ β κ : Type}

def size (d : σ →₀ ℕ) := ∑ i ∈ d.support, d i

theorem size_add (n m : σ →₀ ℕ) : size (n+m) = size n + size m :=
  Finsupp.sum_add_index' (h := fun _ => id) (congrFun rfl) fun _ _ => congrFun rfl

theorem size_single (i : σ) (j : ℕ) : size (Finsupp.single i j) = j :=
  Finsupp.sum_single_index (h := fun _ => id) rfl

theorem size_zero (d : σ →₀ ℕ) : size d = 0 ↔ d = 0 := by
  simp only [size,Finset.sum_eq_zero_iff,Finsupp.mem_support_iff,ne_eq,not_imp_self,
    DFunLike.ext_iff,Finsupp.coe_zero,Pi.zero_apply]

theorem le_size (n : σ →₀ ℕ) (i : σ) : n i ≤ size n := by
  by_cases h : i ∈ n.support
  · exact Finset.single_le_sum (f:=fun j => n j) (fun _ _ => Nat.zero_le _) h
  rw [Finsupp.notMem_support_iff.mp h]
  exact Nat.zero_le _

theorem size_pair (n m : σ →₀ ℕ) : size (n.sumElim m) = size n + size m := by
  classical
  let l : Finset (σ ⊕ σ) := n.support.image Sum.inl
  let r : Finset (σ ⊕ σ) := m.support.image Sum.inr
  have h : (n.sumElim m).support = l ∪ r := by
    ext i
    cases i <;> simp [l,r,Finsupp.mem_support_iff]
  have hd : Disjoint l r := by simp [l,r,Finset.disjoint_left]
  rw [size,h,Finset.sum_union hd,Finset.sum_image Sum.inl_injective.injOn,
    Finset.sum_image Sum.inr_injective.injOn]
  rfl

def dilate : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ := aeval fun i => (2:ℂ) • X i

def topTen (P : MvPolynomial σ ℂ) := dilate P - (256:ℂ) • P

def TwoDegrees (P : MvPolynomial σ ℂ) := dilate (topTen P) = (1024:ℂ) • topTen P

theorem dilate_X (i : σ) : dilate (X i) = (2:ℂ) • X i := by rw [dilate,aeval_X]

theorem eval_dilate (z : σ → ℂ) (P : MvPolynomial σ ℂ) :
    eval z (dilate P) = eval (fun i => 2*z i) P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [algHom_C,algebraMap_eq,eval_C,eval_C]
  | add f g hf hg => rw [map_add,map_add,map_add,hf,hg]
  | mul_X f i ih =>
    rw [map_mul,map_mul,map_mul,ih,dilate_X,eval_X]
    change _ * aeval (R:=ℂ) z _ = _
    rw [map_smul,aeval_X,smul_eq_mul]

theorem coeff_dilate (n : σ →₀ ℕ) (P : MvPolynomial σ ℂ) :
    coeff n (dilate P) = (2:ℂ)^size n * coeff n P := by
  classical
  induction P using MvPolynomial.induction_on generalizing n with
  | C c =>
    rw [algHom_C,algebraMap_eq,coeff_C]
    by_cases h : n = 0
    · rw [h,(size_zero _).mpr rfl,pow_zero,one_mul]
    simp [Ne.symm h]
  | add f g hf hg => rw [map_add,coeff_add,coeff_add,hf,hg,mul_add]
  | mul_X f i ih =>
    rw [map_mul,dilate_X,mul_smul_comm,coeff_smul,smul_eq_mul,coeff_mul_X',coeff_mul_X']
    split
    · rename_i hi
      have he : size (n - Finsupp.single i 1) + 1 = size n := by
        simpa only [size_add,size_single] using congrArg size
          (Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hi))
      rw [ih,←he,pow_succ]
      ring
    simp

theorem coeff_top (n : σ →₀ ℕ) (P : MvPolynomial σ ℂ) :
    coeff n (topTen P) = ((2:ℂ)^size n - 256) * coeff n P := by
  rw [topTen,coeff_sub,coeff_dilate,coeff_smul,smul_eq_mul,sub_mul]

theorem TwoDegrees.size_eq {P : MvPolynomial σ ℂ} (h : TwoDegrees P)
    (n : σ →₀ ℕ) (hn : n ∈ (topTen P).support) : size n = 10 := by
  have he := congrArg (coeff n) h
  rw [coeff_dilate,coeff_smul,smul_eq_mul] at he
  have hp := mul_right_cancel₀ (MvPolynomial.mem_support_iff.mp hn) he
  have hr : (2:ℝ)^size n = 2^10 := by
    norm_num
    exact_mod_cast hp
  exact (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective hr

theorem TwoDegrees.support_size {P : MvPolynomial σ ℂ} (h : TwoDegrees P)
    (n : σ →₀ ℕ) (hn : n ∈ P.support) : size n ≤ 10 := by
  by_cases he : n ∈ (topTen P).support
  · exact (h.size_eq n he).le
  have hh := MvPolynomial.notMem_support_iff.mp he
  rw [coeff_top] at hh
  have hp := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (MvPolynomial.mem_support_iff.mp hn))
  have hr : (2:ℝ)^size n = 2^8 := by
    norm_num
    exact_mod_cast hp
  have hf := (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective hr
  omega

theorem substitute_dilate (s : ℝ) (T : Finset β) (P : MvPolynomial (Label (↥T) κ) ℂ) :
    dilate (substitute s T P) = substitute s T (dilate P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [algHom_C,algebraMap_eq]
  | add f g hf hg => rw [map_add,map_add,map_add,map_add,hf,hg]
  | mul_X f i ih =>
    rw [map_mul,map_mul,map_mul,map_mul,ih,dilate_X,map_smul]
    congr 1
    simp only [substitute,aeval_X,symbol,map_add,map_smul,dilate_X,smul_add]
    exact congrArg₂ (· + ·) (smul_comm _ _ _) (smul_comm _ _ _)

theorem substitute_top (s : ℝ) (T : Finset β) (P : MvPolynomial (Label (↥T) κ) ℂ) :
    topTen (substitute s T P) = substitute s T (topTen P) := by
  rw [topTen,topTen,substitute_dilate,map_sub,map_smul]

theorem TwoDegrees.subst {T : Finset β} {P : MvPolynomial (Label (↥T) κ) ℂ}
    (h : TwoDegrees P) (s : ℝ) : TwoDegrees (substitute s T P) := by
  rw [TwoDegrees,substitute_top,substitute_dilate,h,map_smul]

#print axioms size_add
#print axioms size_single
#print axioms size_zero
#print axioms le_size
#print axioms size_pair
#print axioms dilate_X
#print axioms eval_dilate
#print axioms coeff_dilate
#print axioms coeff_top
#print axioms TwoDegrees.size_eq
#print axioms TwoDegrees.support_size
#print axioms substitute_dilate
#print axioms substitute_top
#print axioms TwoDegrees.subst
end ADM.SplitWick.Domain

import SplitWickNormal
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Nat.Factorial.Basic

/-! # Positive factorial inner product on finite occupation polynomials

The alphabet may be infinite. All sums here are finite because each
polynomial, and each exponent vector in its support, is finitely supported.
-/
noncomputable section
namespace ADM.SplitWick.Grid
open MvPolynomial
open scoped ComplexConjugate
variable {σ : Type}
set_option maxHeartbeats 500000

def weight (n : σ →₀ ℕ) : ℝ := n.prod fun _ k => (k.factorial:ℝ)

theorem weight_pos (n : σ →₀ ℕ) : 0 < weight n := by
  apply Finset.prod_pos
  intro i _
  change (0:ℝ) < ((n i).factorial:ℝ)
  exact_mod_cast Nat.factorial_pos (n i)

@[simp] theorem weight_zero : weight (0 : σ →₀ ℕ) = 1 := by simp [weight]

theorem weight_succ (n : σ →₀ ℕ) (i : σ) :
    weight (n + Finsupp.single i 1) = ((n i:ℝ)+1) * weight n := by
  classical
  let s := insert i n.support
  have hi : i ∈ s := Finset.mem_insert_self _ _
  have hn : n.support ⊆ s := Finset.subset_insert _ _
  have ht : (n + Finsupp.single i 1).support ⊆ s := by
    apply Finset.Subset.trans Finsupp.support_add
    apply Finset.union_subset hn
    exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr hi)
  have he (u : σ →₀ ℕ) (h : u.support ⊆ s) :
      weight u = ((u i).factorial:ℝ) * ∏ j ∈ s.erase i, ((u j).factorial:ℝ) := by
    rw [weight,Finsupp.prod_of_support_subset _ h _ (by simp)]
    exact (Finset.mul_prod_erase s _ hi).symm
  rw [he _ ht,he _ hn,Finsupp.add_apply,Finsupp.single_eq_same,Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro j hj
  rw [Finsupp.add_apply,Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1,add_zero]

def gram (f g : MvPolynomial σ ℂ) : ℂ :=
  f.sum fun n a => (weight n:ℂ) * (conj a * coeff n g)

theorem gram_monomial (n : σ →₀ ℕ) (a : ℂ) (g : MvPolynomial σ ℂ) :
    gram (monomial n a) g = (weight n:ℂ) * (conj a * coeff n g) := by
  rw [gram,MvPolynomial.sum_monomial_eq (by simp)]

@[simp] theorem gram_unit (g : MvPolynomial σ ℂ) : gram 1 g = coeff 0 g := by
  change gram (monomial 0 1) g = _
  rw [gram_monomial]
  simp

private theorem gram_over (f g : MvPolynomial σ ℂ) {s : Finset (σ →₀ ℕ)}
    (h : f.support ⊆ s) :
    gram f g = ∑ n ∈ s, (weight n:ℂ) * (conj (coeff n f) * coeff n g) := by
  rw [gram,MvPolynomial.sum_def]
  apply Finset.sum_subset h
  intro n _ hn
  simp [MvPolynomial.notMem_support_iff.mp hn]

theorem gram_symm (f g : MvPolynomial σ ℂ) : conj (gram g f) = gram f g := by
  classical
  let s := f.support ∪ g.support
  rw [gram_over g f (s:=s) Finset.subset_union_right,
    gram_over f g (s:=s) Finset.subset_union_left,map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [map_mul,map_mul,Complex.conj_ofReal,starRingEnd_self_apply,mul_comm (coeff n g)]

theorem gram_add_right (f g h : MvPolynomial σ ℂ) :
    gram f (g+h) = gram f g + gram f h := by
  simp only [gram,MvPolynomial.sum_def,coeff_add,mul_add,Finset.sum_add_distrib]

theorem gram_add_left (f g h : MvPolynomial σ ℂ) :
    gram (f+g) h = gram f h + gram g h := by
  rw [←gram_symm,gram_add_right,map_add,gram_symm,gram_symm]

theorem gram_smul_right (f g : MvPolynomial σ ℂ) (r : ℂ) :
    gram f (r • g) = r * gram f g := by
  simp only [gram,MvPolynomial.sum_def,coeff_smul,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro _ _
  ring

theorem gram_smul_left (f g : MvPolynomial σ ℂ) (r : ℂ) :
    gram (r • f) g = conj r * gram f g := by
  rw [←gram_symm,gram_smul_right,map_mul,gram_symm]

theorem gram_pos {f : MvPolynomial σ ℂ} (hf : f ≠ 0) : 0 < (gram f f).re := by
  rw [gram,MvPolynomial.sum_def,Complex.re_sum]
  refine Finset.sum_pos (fun n hn => ?_) (MvPolynomial.support_nonempty.mpr hf)
  rw [mul_comm (conj _),Complex.mul_conj,←Complex.ofReal_mul,Complex.ofReal_re]
  exact mul_pos (weight_pos n) (Complex.normSq_pos.mpr (MvPolynomial.mem_support_iff.mp hn))

/-- Supply a genuine inner product without installing a global competing
instance on the polynomial ring. -/
def core (σ : Type) : InnerProductSpace.Core ℂ (MvPolynomial σ ℂ) where
  inner := gram
  conj_inner_symm := gram_symm
  re_inner_nonneg f := by
    by_cases hf : f = 0
    · change 0 ≤ (gram f f).re
      simp [hf,gram]
    exact (gram_pos hf).le
  add_left := gram_add_left
  smul_left := gram_smul_left
  definite f h := by
    by_contra hf
    have hp := gram_pos hf
    change gram f f = 0 at h
    simp [h] at hp

#print axioms weight_pos
#print axioms weight_zero
#print axioms weight_succ
#print axioms gram_monomial
#print axioms gram_unit
#print axioms gram_symm
#print axioms gram_add_right
#print axioms gram_add_left
#print axioms gram_smul_right
#print axioms gram_smul_left
#print axioms gram_pos
#print axioms core
end ADM.SplitWick.Grid

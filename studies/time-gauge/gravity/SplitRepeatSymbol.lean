import SplitGravity

/-! # Wick quantization respects real polynomial identities -/
noncomputable section
namespace ADM.Split.Repeat
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {ι α κ A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}

open MvPolynomial

def counts : List ι → (ι →₀ ℕ)
  | [] => 0
  | a::l => Finsupp.single a 1 + counts l

theorem counts_eq (l : List ι) : Finsupp.toMultiset (counts l) = ↑l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [counts,map_add,Finsupp.toMultiset_single,one_smul,ih, Multiset.singleton_add]
    rfl

def symbol (P : Block ι) : MvPolynomial ι ℂ :=
  ∑ i ∈ P.terms, (P.c i:ℂ) • monomial (counts (P.w i)) (1:ℂ)

theorem real_word (x : ι → ℝ) (l : List ι) :
    Wave.realValue x (monomial (counts l) 1) = (mono x l:ℂ) := by
  induction l with
  | nil => simp [counts,Wave.realValue,monomial_eq,mono]
  | cons a l ih =>
    rw [counts,add_comm,monomial_add_single,pow_one,mono_cons,Complex.ofReal_mul]
    simp only [Wave.realValue,map_mul,eval_X] at ih ⊢
    rw [ih,mul_comm]

theorem real_symbol (x : ι → ℝ) (P : Block ι) :
    Wave.realValue x (symbol P) = (P.eval x:ℂ) := by
  simp only [Wave.realValue,symbol,map_sum,Block.eval,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_eq_C_mul,map_mul,eval_C,Complex.ofReal_mul]
  exact congrArg _ (real_word x (P.w i))

def liftW (F : Family ι A) : MvPolynomial ι ℂ →ₗ[ℂ] A :=
  (basisMonomials ι ℂ).constr ℂ fun s => F.W (Finsupp.toMultiset s).toList

theorem lift_word (F : Family ι A) (l : List ι) :
    liftW F (monomial (counts l) 1) = F.W l := by
  change liftW F ((basisMonomials ι ℂ) (counts l)) = _
  rw [liftW,Module.Basis.constr_basis]
  exact F.W_perm (Multiset.coe_eq_coe.mp (by rw [Multiset.coe_toList,counts_eq]))

theorem lift_symbol (F : Family ι A) (P : Block ι) :
    liftW F (symbol P) = P.wick F := by
  simp only [symbol,map_sum,map_smul,lift_word,Block.wick]

/-- At one cutoff, equality of classical symbols on all real configurations
is enough for equality of the whole Wick operators, including off-vacuum tests. -/
theorem wick_ext (F : Family ι A) {P Q : Block ι} (h : ∀ x, P.eval x = Q.eval x) :
    P.wick F = Q.wick F := by
  rw [←lift_symbol,←lift_symbol]
  apply congrArg (liftW F)
  exact Wave.real_ext fun x => by rw [real_symbol,real_symbol,h]

theorem wick_zero (F : Family ι A) {P : Block ι} (h : ∀ x, P.eval x = 0) :
    P.wick F = 0 := by
  have he : symbol P = 0 := Wave.real_ext fun x => by
    rw [real_symbol,h,Complex.ofReal_zero]
    simp [Wave.realValue]
  rw [←lift_symbol,he,map_zero]

#print axioms counts_eq
#print axioms real_word
#print axioms real_symbol
#print axioms lift_word
#print axioms lift_symbol
#print axioms wick_ext
#print axioms wick_zero

end ADM.Split.Repeat

import Formal.ClockCopies

/-!
Overlaps multiply and energies add for product waves.
These identities need no assumption that the underlying
Hamiltonian has only two energy levels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Register
open Readout Resonance

variable {X : Type} [Fintype X]

open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]

def tensor (v : I → X → ℂ) (x : I → X) := ∏ i, v i (x i)

theorem tensor_dot (v w : I → X → ℂ) :
    dot (tensor v) (tensor w) = ∏ i, dot (v i) (w i) := by
  rw [show ∏ i, dot (v i) (w i) =
    ∑ x : I → X, ∏ i, conj (v i (x i))*w i (x i) from
    Fintype.prod_sum (fun i y => conj (v i y)*w i y)]
  simp only [dot,tensor,map_prod,prod_mul_distrib]

omit [Fintype X] in
theorem factor (v : I → X → ℂ) (i : I) (x : I → X) (z : X) :
    tensor v (Function.update x i z) = (∏ j ∈ univ.erase i, v j (x j))*v i z := by
  rw [tensor,← prod_erase_mul _ _ (mem_univ i),Function.update_self]
  congr 1
  exact prod_congr rfl fun j h => by rw [Function.update_of_ne (mem_erase.mp h).1]

variable (G : Operator X)
omit [Fintype X] in
theorem local_eigen (v : I → X → ℂ) (i : I) (r : ℝ) (p : Eigen G r (v i)) :
    Eigen (onSite G i) r (tensor v) := by
  funext x
  let a := ∏ j ∈ univ.erase i, v j (x j)
  change G (fun z => tensor v (Function.update x i z)) (x i) = (r:ℂ)*tensor v x
  have k : (fun z => tensor v (Function.update x i z)) = a • v i := funext (factor v i x)
  rw [k,map_smul,show G (v i) = _ from p,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  have h : tensor v x = a*v i (x i) := (prod_erase_mul _ _ (mem_univ i)).symm
  rw [h]; ring

omit [Fintype X] in
theorem tensor_eigen (v : I → X → ℂ) (r : I → ℝ) (p : ∀ i, Eigen G (r i) (v i)) :
    Eigen (copies G I) (∑ i, r i) (tensor v) := by
  have h (i : I) : onSite G i (tensor v) = (r i:ℂ) • tensor v := local_eigen G v i _ (p i)
  rw [Eigen,copies,LinearMap.sum_apply,Complex.ofReal_sum,sum_smul]
  exact sum_congr rfl fun i _ => h i

structure Pair (G : Operator X) (δ : ℝ) extends Modes X where
  base : Eigen G 1 g
  excited : Eigen G (1+δ) h

variable {G} {δ : ℝ} (P : Pair G δ)

def letter (b : Bool) := if b then P.h else P.g
def word (a : I → Bool) := tensor fun i => letter P (a i)
def count (a : I → Bool) := ∑ i, if a i then (1:ℕ) else 0

theorem letter_dot (b c : Bool) : dot (letter P b) (letter P c) = if b = c then 1 else 0 := by
  cases b <;> cases c <;> simp [letter,dot_self,P.low,P.high,P.distinct,disjoint P.toModes]

theorem word_dot (a b : I → Bool) : dot (word P a) (word P b) = if a = b then 1 else 0 := by
  rw [word,word,tensor_dot]
  by_cases p : a = b
  · simp [p,letter_dot]
  rw [if_neg p]
  obtain ⟨i,h⟩ := Function.ne_iff.mp p
  exact prod_eq_zero (mem_univ i) (by rw [letter_dot,if_neg h])

theorem word_energy (a : I → Bool) :
    Eigen (copies G I) (Fintype.card I+count a*δ) (word P a) := by
  let r (i : I) := 1 + (if a i then (1:ℕ) else 0) * δ
  have h : ∑ i, r i = Fintype.card I+count a*δ := by
    simp only [r,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,← sum_mul,
      count,Nat.cast_sum]
  rw [← h]
  apply tensor_eigen
  intro i
  by_cases b : a i
  · simpa [r,b,letter] using P.excited
  simpa [r,b,letter] using P.base

end ClockNetwork.Register

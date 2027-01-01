import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Product weights for independent repetitions of a finite measurement -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Trials
open scoped Classical
variable {ι : Type*} {n : ℕ} {p : ι → ℝ} {ε : ℝ}

abbrev Record (ι : Type*) (n : ℕ) := Fin n → ι

/-- Probability of this ordered record from n independent runs. -/
def weight (p : ι → ℝ) (a : Record ι n) : ℝ := ∏ j, p (a j)

/-- The number and relative frequency of occurrences of the given outcome. -/
def count (a : Record ι n) (i : ι) : ℕ := (Finset.univ.filter (fun j => a j = i)).card

def empirical (a : Record ι n) (i : ι) : ℝ := count a i / (n:ℝ)

def mass (p : ι → ℝ) (S : Finset (Record ι n)) : ℝ := ∑ a ∈ S, weight p a

theorem weight_nonneg (hp : ∀ i, 0 ≤ p i) (a : Record ι n) : 0 ≤ weight p a :=
  Finset.prod_nonneg (fun _ _ => hp _)

theorem count_le (a : Record ι n) (i : ι) : count a i ≤ n := by
  simpa using (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun j => a j = i))

theorem empirical_eq (a : Record ι n) (i : ι) :
    empirical a i = (∑ j, if a j = i then (1:ℝ) else 0) / n := by
  simp [empirical,count]

theorem empirical_nonneg (a : Record ι n) (i : ι) : 0 ≤ empirical a i := by
  unfold empirical
  positivity

variable [Fintype ι]

theorem weight_sum (h1 : ∑ i, p i = 1) (n : ℕ) :
    ∑ a : Record ι n, weight p a = 1 := by
  unfold weight
  rw [← Fintype.sum_pow,h1,one_pow]

theorem mass_range (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (S : Finset (Record ι n)) : mass p S ∈ Set.Icc 0 1 :=
  ⟨Finset.sum_nonneg (fun a _ => weight_nonneg hp a),
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun a _ _ => weight_nonneg hp a)).trans_eq (weight_sum h1 n)⟩

theorem empirical_sum (hn : 0 < n) (a : Record ι n) :
    ∑ i, empirical a i = 1 := by
  simp_rw [empirical_eq]
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [hn.ne']

/-- Exact expectation factorization, with different functions on different trials. -/
theorem factor (p : ι → ℝ) (f : Fin n → ι → ℝ) :
    ∑ a : Record ι n, weight p a * ∏ j, f j (a j) =
      ∏ j, ∑ i, p i * f j i := by
  rw [Fintype.prod_sum (κ:=fun _ => ι)]
  exact Finset.sum_congr rfl fun a _ => (Finset.prod_mul_distrib).symm

theorem marginal (h1 : ∑ i, p i = 1) (j : Fin n) (f : ι → ℝ) :
    ∑ a : Record ι n, weight p a * f (a j) = ∑ i, p i * f i := by
  let g (k : Fin n) (i : ι) := if k = j then f i else 1
  have hr (k : Fin n) : ∑ i, p i * g k i = if k = j then ∑ i, p i * f i else 1 := by
    by_cases h : k = j <;> simp [g,h,h1]
  have hs := factor p g
  simp_rw [hr] at hs
  simpa [g] using hs

/-- Independence of distinct trials, obtained from the actual product law. -/
theorem pair (h1 : ∑ i, p i = 1) {j k : Fin n} (hne : j ≠ k) (f g : ι → ℝ) :
    ∑ a : Record ι n, weight p a * (f (a j) * g (a k)) =
      (∑ i, p i * f i) * (∑ i, p i * g i) := by
  let u (r : Fin n) (i : ι) := (if r = j then f i else 1) * (if r = k then g i else 1)
  have hr (r : Fin n) : ∑ i, p i * u r i =
      (if r = j then ∑ i, p i * f i else 1) *
        (if r = k then ∑ i, p i * g i else 1) := by
    by_cases hj : r = j
    · subst r; simp [u,hne]
    by_cases hk : r = k <;> simp [u,hj,hk,h1,hne.symm]
  have hs := factor p u
  simp_rw [hr] at hs
  simpa only [u,Finset.prod_mul_distrib,Fintype.prod_ite_eq'] using hs

#print axioms weight_sum
#print axioms empirical_sum
#print axioms factor
#print axioms pair
end ADM.Quantum.Osgood.Quadratic.Canonical.Trials

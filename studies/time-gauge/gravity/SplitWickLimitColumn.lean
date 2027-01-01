import SplitWickLimitForm

/-! # A vacuum column can fail to represent a Hilbert vector

A fixed nonzero matrix element at infinitely many distinct occupations
violates the Cauchy-Schwarz bound of every Hilbert-space representative.
-/
noncomputable section
namespace ADM.SplitWick.Wave
open Grid MvPolynomial
open scoped ComplexConjugate
set_option maxHeartbeats 750000
variable {β κ : Type}

theorem vacuum_extract (s : ℝ) (T : Finset β) (n : (β × κ) →₀ ℕ)
    (P : MvPolynomial (Label (↥T) κ) ℂ) :
    extract s T n 0 P =
      (Real.sqrt (weight n):ℂ) * coeff (n.sumElim 0) (substitute s T P) := by
  classical
  have hz : 0 ∈ (below_finite n).toFinset :=
    (below_finite n).mem_toFinset.mpr (show 0 ≤ n from fun i => Nat.zero_le (n i))
  rw [extract_apply,weight_zero,Real.sqrt_one,Complex.ofReal_one,mul_one,
    kernel,Finset.mul_sum,coeff_sum,Finset.sum_eq_single_of_mem 0 hz]
  · have he : (0 : (β × κ) →₀ ℕ).sumElim (0 : (β × κ) →₀ ℕ) = 0 := by
      ext i
      cases i <;> simp
    simp [he]
  intro k _ hk
  rw [coeff_mul_monomial',if_neg]
  intro h
  exact hk (Finsupp.ext fun i => Nat.eq_zero_of_le_zero (h (Sum.inr i)))

theorem basis_vacuum : basis (0 : (β × κ) →₀ ℕ) = (1 : Poly β κ) := by
  simp [basis,number]

/-- A necessary condition for representing the tested column by a vector
in any Hilbert completion with the given inner product. -/
def BoundedColumn (B : Form β κ) (v : Poly β κ) : Prop :=
  ∃ D : ℝ, ∀ u, Complex.normSq (B u v) ≤ D * (gram u u).re

private theorem gram_basis_sum (n : ℕ → (β × κ) →₀ ℕ) (hn : Function.Injective n)
    (S : Finset ℕ) :
    gram (∑ i ∈ S, basis (n i)) (∑ i ∈ S, basis (n i)) = (S.card : ℂ) := by
  classical
  have ha (f : Poly β κ) (J : Finset ℕ) :
      gram f (∑ j ∈ J, basis (n j)) = ∑ j ∈ J, gram f (basis (n j)) := by
    induction J using Finset.induction_on with
    | empty => simp [gram]
    | @insert i J hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,gram_add_right,ih]
  rw [ha]
  calc
    _ = ∑ _i ∈ S, (1:ℂ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [←gram_symm,ha]
      simp [basis_gram,hn.eq_iff,hi]
    _ = _ := by simp

theorem unbounded_column (B : Form β κ) (v : Poly β κ) (n : ℕ → (β × κ) →₀ ℕ)
    (hn : Function.Injective n) (c : ℂ) (hc : c ≠ 0) (h : ∀ i, B (basis (n i)) v = c) :
    ¬BoundedColumn B v := by
  rintro ⟨D,hD⟩
  have hpos := Complex.normSq_pos.mpr hc
  obtain ⟨N,hN⟩ := exists_nat_gt (max (D / Complex.normSq c) 0)
  have hgt := (div_lt_iff₀ hpos).mp ((le_max_left _ _).trans_lt hN)
  have hNpos := (le_max_right _ _).trans_lt hN
  have hvalue (S : Finset ℕ) : B (∑ i ∈ S, basis (n i)) v = (S.card:ℂ) * c := by
    rw [map_sum,LinearMap.sum_apply]
    simp only [h,Finset.sum_const,nsmul_eq_mul]
  have hb := hD (∑ i ∈ Finset.range N, basis (n i))
  rw [hvalue,gram_basis_sum n hn,Finset.card_range,Complex.natCast_re,Complex.normSq_mul,
    Complex.normSq_natCast] at hb
  exact (not_lt.mpr hb) (by
    calc
      D * (N:ℝ) < ((N:ℝ) * Complex.normSq c) * N := mul_lt_mul_of_pos_right hgt hNpos
      _ = _ := by ring)

#print axioms vacuum_extract
#print axioms basis_vacuum
#print axioms unbounded_column
end ADM.SplitWick.Wave

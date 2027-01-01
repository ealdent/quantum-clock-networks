import SplitEnergyColumn

/-! # Positive diagonal tests with eventually visible occupations -/
noncomputable section
namespace ADM.SplitWick.Energy
open Grid Wave Filter Topology MvPolynomial
open scoped ComplexConjugate
set_option maxHeartbeats 650000
variable {β κ : Type}

abbrev Occ (β κ : Type) := (β × κ) →₀ ℕ

private def weighted (d : Occ β κ → ℝ) (y : Poly β κ) : Poly β κ :=
  ∑ n ∈ y.support, monomial n ((d n : ℂ) * coeff n y)

private theorem weighted_coeff (d : Occ β κ → ℝ) (y : Poly β κ) (n : Occ β κ) :
    coeff n (weighted d y) = (d n:ℂ) * coeff n y := by
  classical
  by_cases hn : n ∈ y.support
  · simp [weighted,coeff_sum,hn]
  simp [weighted,coeff_sum,hn,notMem_support_iff.mp hn]

def diagonal (d : Occ β κ → ℝ) : Op β κ where
  toFun := weighted d
  map_add' y z := MvPolynomial.ext _ _ fun n => by
    simp only [coeff_add,weighted_coeff,mul_add]
  map_smul' c y := MvPolynomial.ext _ _ fun n => by
    simp only [RingHom.id_apply,coeff_smul,weighted_coeff,smul_eq_mul,mul_left_comm]

theorem coeff_diagonal (d : Occ β κ → ℝ) (y : Poly β κ) (n : Occ β κ) :
    coeff n (diagonal d y) = (d n:ℂ) * coeff n y := weighted_coeff d y n

theorem diagonal_symm (d : Occ β κ → ℝ) (y z : Poly β κ) :
    gram (diagonal d y) z = gram y (diagonal d z) := by
  classical
  have he (n : Occ β κ) (c : ℂ) : diagonal d (monomial n c) = monomial n (d n * c) := by
    apply MvPolynomial.ext
    intro r
    by_cases hr : n = r <;> simp [coeff_diagonal,hr]
  induction y using MvPolynomial.induction_on' with
  | add y z hy hz => rw [map_add,gram_add_left,gram_add_left,hy,hz]
  | monomial n c =>
    rw [he,gram_monomial,gram_monomial,coeff_diagonal,map_mul,Complex.conj_ofReal]
    ring

theorem diagonal_vacuum (d : Occ β κ → ℝ) (hd : d 0 = 0) :
    diagonal d 1 = 0 := by
  classical
  apply MvPolynomial.ext
  intro n
  by_cases hn : 0 = n
  · subst n
    simp [coeff_diagonal,hd]
  simp [coeff_diagonal,coeff_one,hn]

theorem cost (d : Occ β κ → ℝ) (y : Poly β κ) :
    (gram y (diagonal d y)).re = ∑ n ∈ y.support, weight n * Complex.normSq (coeff n y) * d n := by
  rw [gram,MvPolynomial.sum_def,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [coeff_diagonal,mul_left_comm (conj _),mul_comm (conj _),Complex.mul_conj,
    ←Complex.ofReal_mul,←Complex.ofReal_mul,Complex.ofReal_re]
  ring

private def visible (d : Occ β κ → ℝ) (n : Occ β κ) : ℝ := if 1 ≤ d n then 1 else 0

private theorem visible_le (d : Occ β κ → ℝ) (hd : ∀ n, 0 ≤ d n) (y : Poly β κ) :
    mass (diagonal (visible d) y) ≤ (gram y (diagonal d y)).re := by
  have he : diagonal (visible d) (diagonal (visible d) y) = diagonal (visible d) y := by
    apply MvPolynomial.ext
    intro n
    by_cases hn : 1 ≤ d n <;> simp [coeff_diagonal,visible,hn]
  rw [mass,diagonal_symm,he,cost,cost]
  apply Finset.sum_le_sum
  intro n _
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (weight_pos n).le (Complex.normSq_nonneg _))
  unfold visible
  split
  · assumption
  exact hd n

variable {A : ℕ → Op β κ} {B : Wave.Form β κ} {v : Poly β κ}

/-- Each fixed occupation is eventually detected, with no uniform bound on when. -/
theorem cost_escape (ha : Wave.Converges A B) (h : ¬BoundedColumn B v)
    (d : ℕ → Occ β κ → ℝ) (hd : ∀ j n, 0 ≤ d j n)
    (hc : ∀ n, ∀ᶠ j in atTop, 1 ≤ d j n) :
    Tendsto (fun j => (gram (A j v) (diagonal (d j) (A j v))).re) atTop atTop := by
  apply tendsto_atTop_mono (fun j => visible_le (d j) (hd j) (A j v))
  apply escape h
  intro u
  refine (ha u v).congr' ?_
  have hu : ∀ᶠ j in atTop, ∀ n ∈ u.support, 1 ≤ d j n := by
    rw [eventually_all_finset]
    exact fun n _ => hc n
  filter_upwards [hu] with j hj
  rw [gram,gram,MvPolynomial.sum_def,MvPolynomial.sum_def]
  apply Finset.sum_congr rfl
  intro n hn
  simp [coeff_diagonal,visible,hj n hn]

/-- Allow the vacuum to be in the kernel at every cutoff. -/
theorem excited_escape (ha : Wave.Converges A B) (h : ¬BoundedColumn B v)
    (d : ℕ → Occ β κ → ℝ) (hd : ∀ j n, 0 ≤ d j n)
    (hc : ∀ n, n ≠ 0 → ∀ᶠ j in atTop, 1 ≤ d j n) :
    Tendsto (fun j => (gram (A j v) (diagonal (d j) (A j v))).re) atTop atTop := by
  classical
  let e (j : ℕ) (n : Occ β κ) := d j n + if n = 0 then 1 else 0
  have hh := cost_escape ha h e (fun j n => add_nonneg (hd j n) (by split <;> simp)) (by
    intro n
    by_cases hn : n = 0
    · exact Eventually.of_forall fun j => by simpa [e,hn] using hd j 0
    simpa [e,hn] using hc n hn)
  refine (hh.atTop_add ((Complex.continuous_normSq.tendsto _).comp (ha 1 v)).neg).congr' ?_
  refine Eventually.of_forall fun j => ?_
  let y := A j v
  have he : diagonal (e j) y = diagonal (d j) y + (gram 1 y) • (1 : Poly β κ) := by
    apply MvPolynomial.ext
    intro n
    by_cases hn : n = 0
    · subst n
      simp [coeff_diagonal,gram_unit,coeff_smul,e,add_mul]
    simp [coeff_diagonal,coeff_smul,coeff_one,e,hn,Ne.symm hn]
  change (gram y (diagonal (e j) y)).re + -Complex.normSq (gram 1 y) = _
  rw [he,gram_add_right,gram_smul_right,←gram_symm y 1,Complex.mul_conj,Complex.add_re,
    Complex.ofReal_re,add_neg_cancel_right]

#print axioms Occ
#print axioms diagonal
#print axioms coeff_diagonal
#print axioms diagonal_symm
#print axioms diagonal_vacuum
#print axioms cost
#print axioms cost_escape
#print axioms excited_escape
end ADM.SplitWick.Energy

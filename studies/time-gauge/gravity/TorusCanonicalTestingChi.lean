import TorusCanonicalTrialsBase

/-! # Finite likelihood-ratio second moments and arbitrary randomized decisions -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Trials
open scoped Classical
variable {ι : Type*} {n : ℕ} {p : ι → ℝ} {ε : ℝ}
variable [Fintype ι] {q : ι → ℝ} {m e : ℝ}

/-- Second moment of the likelihood ratio under the reference law. -/
def ratioMoment (p q : ι → ℝ) : ℝ := ∑ i, p i ^ 2 / q i

theorem ratioMoment_sub_one (h1 : ∑ i, p i = 1) (hq : ∑ i, q i = 1)
    (hpos : ∀ i, 0 < q i) :
    ratioMoment p q - 1 = ∑ i, (p i - q i)^2 / q i := by
  have h (i : ι) : (p i - q i)^2 / q i = p i^2 / q i - 2*p i + q i := by
    field_simp [(hpos i).ne']
    ring
  simp_rw [h]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,h1,hq,ratioMoment]
  ring

theorem ratioMoment_weight (p q : ι → ℝ) (n : ℕ) :
    ratioMoment (weight (n:=n) p) (weight q) = (ratioMoment p q)^n := by
  unfold ratioMoment weight
  rw [Fintype.sum_pow]
  exact Finset.sum_congr rfl fun a _ => by
    rw [Finset.prod_div_distrib,Finset.prod_pow]

theorem ratioMoment_le (h1 : ∑ i, p i = 1) (hq : ∑ i, q i = 1)
    (hm : 0 < m) (hmin : ∀ i, m ≤ q i) (hclose : ∀ i, |p i - q i| ≤ ε) :
    ratioMoment p q ≤ 1 + (Fintype.card ι:ℝ) * ε^2 / m := by
  have h : ratioMoment p q - 1 ≤ ∑ _ : ι, ε^2/m := by
    rw [ratioMoment_sub_one h1 hq (fun i => hm.trans_le (hmin i))]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := pow_le_pow_left₀ (abs_nonneg _) (hclose i) 2
    rw [sq_abs] at hi
    exact div_le_div₀ (sq_nonneg _) hi hm (hmin i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_div_assoc] at h
  linarith only [h]

/-- The decision can depend on the whole observation and use independent
randomization. Center its vote at the allowed false-positive probability. -/
theorem testing_moment (h1 : ∑ i, p i = 1) (hq : ∑ i, q i = 1)
    (hpos : ∀ i, 0 < q i) {d : ι → ℝ} (hd : ∀ i, d i ∈ Set.Icc (0:ℝ) 1)
    (hf : e < 1/2) (hP : 1 - e ≤ ∑ i, p i * d i) (hQ : ∑ i, q i * d i ≤ e) :
    (1-2*e)^2 ≤ (ratioMoment p q - 1) * (e*(1-e)) := by
  have hδ : 0 ≤ 1-2*e := by linarith only [hf]
  have hmean : 1-2*e ≤ ∑ i, (p i - q i)*(d i-e) := by
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, hq]
    linarith only [hP,hQ]
  have hvar : ∑ i, q i*(d i-e)^2 ≤ e*(1-e) := by
    calc
      _ ≤ ∑ i, ((1-2*e)*(q i*d i) + q i*e^2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi := mul_nonneg (hpos i).le (mul_nonneg (hd i).1 (sub_nonneg.mpr (hd i).2))
        linarith only [hi]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hq]
        linarith only [mul_le_mul_of_nonneg_left hQ hδ]
  rw [ratioMoment_sub_one h1 hq hpos]
  have hnn (i : ι) (_ : i ∈ Finset.univ) : 0 ≤ (p i-q i)^2 / q i :=
    div_nonneg (sq_nonneg _) (hpos i).le
  refine (pow_le_pow_left₀ hδ hmean 2).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left hvar (Finset.sum_nonneg hnn)))
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul _ hnn
    (fun i _ => mul_nonneg (hpos i).le (sq_nonneg _)) fun i _ => ?_
  rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ (hpos i).ne']

#print axioms ratioMoment_weight
#print axioms ratioMoment_le
#print axioms testing_moment
end ADM.Quantum.Osgood.Quadratic.Canonical.Trials

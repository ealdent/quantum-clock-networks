import TorusCanonicalTrialsBase

/-! # Exact multinomial mean squared error -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Trials
open scoped Classical
variable {ι : Type*} {n : ℕ} {p : ι → ℝ} {ε : ℝ}
variable [Fintype ι]

theorem centered_sum (h1 : ∑ i, p i = 1) {f : ι → ℝ} (h0 : ∑ i, p i * f i = 0)
    (n : ℕ) :
    ∑ a : Record ι n, weight p a * (∑ j, f (a j))^2 =
      n * ∑ i, p i * (f i)^2 := by
  have cross (j k : Fin n) :
      ∑ a : Record ι n, weight p a * (f (a j) * f (a k)) =
        if j = k then ∑ i, p i * (f i)^2 else 0 := by
    by_cases he : j = k
    · subst k
      rw [if_pos rfl]
      simp only [sq]
      exact marginal h1 j (fun i => f i * f i)
    rw [if_neg he,pair h1 he,h0,zero_mul]
  have row (j : Fin n) :
      ∑ a : Record ι n, weight p a * (f (a j) * ∑ k, f (a k)) =
        ∑ i, p i * (f i)^2 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [cross]
    simp
  have expand (a : Record ι n) :
      weight p a * (∑ j, f (a j))^2 =
        ∑ j, weight p a * (f (a j) * ∑ k, f (a k)) := by
    rw [sq,Finset.sum_mul,Finset.mul_sum]
  simp_rw [expand]
  rw [Finset.sum_comm]
  simp_rw [row]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

private def score (p : ι → ℝ) (i k : ι) := (if k = i then (1:ℝ) else 0) - p i

private theorem score_mean (h1 : ∑ i, p i = 1) (i : ι) :
    ∑ k, p k * score p i k = 0 := by
  simp only [score,mul_sub,mul_ite,mul_one,mul_zero,Finset.sum_sub_distrib,← Finset.sum_mul]
  simp [h1]

private theorem score_sq (h1 : ∑ i, p i = 1) (i : ι) :
    ∑ k, p k * (score p i k)^2 = p i * (1-p i) := by
  have he (k : ι) : p k * (score p i k)^2 =
      (if k = i then p k * (1 - 2*p i) else 0) + p k * (p i)^2 := by
    by_cases h : k = i
    · rw [score,if_pos h,if_pos h]
      ring
    rw [score,if_neg h,if_neg h]
    ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,Fintype.sum_ite_eq',← Finset.sum_mul,h1]
  ring

omit [Fintype ι] in
private theorem score_total (hn : 0 < n) (a : Record ι n) (i : ι) :
    empirical a i - p i = (∑ j, score p i (a j)) / n := by
  simp only [score,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,empirical_eq]
  have hp : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [sub_div,mul_div_cancel_left₀ _ hp]

theorem variance (h1 : ∑ i, p i = 1) (hn : 0 < n) (i : ι) :
    ∑ a : Record ι n, weight p a * (empirical a i - p i)^2 =
      p i * (1-p i) / n := by
  simp_rw [score_total (p:=p) hn,div_pow,← mul_div_assoc,div_eq_mul_inv]
  rw [← Finset.sum_mul,centered_sum h1 (score_mean h1 i),score_sq h1]
  have hp : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

theorem total_variance (h1 : ∑ i, p i = 1) (hn : 0 < n) :
    ∑ a : Record ι n, weight p a * ∑ i, (empirical a i - p i)^2 =
      (1 - ∑ i, (p i)^2) / n := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [variance h1 hn,div_eq_mul_inv]
  rw [← Finset.sum_mul]
  simp only [mul_sub,mul_one,← sq,Finset.sum_sub_distrib,h1]

#print axioms centered_sum
#print axioms variance
#print axioms total_variance
end ADM.Quantum.Osgood.Quadratic.Canonical.Trials

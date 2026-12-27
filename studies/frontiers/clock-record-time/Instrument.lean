import Frontiers.clock_record_time.extensions.Paired

/-! Clock-only instruments. A phase table w is a complex Hadamard matrix
without its normalization. The Kraus matrix acts only on the clock index.
No restriction on the apparatus Hamiltonian is imposed. -/
namespace PairedTest
open Finset SectorTest
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def Orthogonal (w : I → I → ℂ) : Prop :=
  ∀ i k, ∑ j, star (w j i) * w j k = if i = k then (d I : ℂ) else 0

def Complete (K : I → I → I → ℂ) : Prop :=
  ∀ i k, ∑ j, ∑ c, star (K j c i) * K j c k = if i = k then 1 else 0

def coeff (a b : ℝ) (c i : I) : ℝ := if c = i then a else b

def kraus (w : I → I → ℂ) (a b : ℝ) (j c i : I) : ℂ :=
  ((z I * coeff a b c i : ℝ) : ℂ) * star (w j c) * w j i

def result (K : I → I → I → ℂ) (jc ir : I × I) : ℂ :=
  if ir.1 = ir.2 then (z I : ℂ) * K jc.1 jc.2 ir.1 else 0

theorem coeff_sum (a b : ℝ) (c : I) :
    ∑ i, coeff a b c i = a + (d I - 1)*b := by
  have h (i : I) : coeff a b c i = (if c = i then a-b else 0) + b := by
    by_cases e : c = i <;> simp [e, coeff]
  simp only [h, sum_add_distrib, sum_ite_eq, mem_univ, if_true, sum_const, card_univ,
    nsmul_eq_mul, d]
  ring

theorem coeff_sq (a b : ℝ) (c : I) :
    ∑ i, coeff a b c i ^ 2 = a^2 + (d I - 1)*b^2 := by
  simpa only [coeff, ite_pow] using coeff_sum (a^2) (b^2) c

omit [Fintype I] in
theorem coeff_swap (a b : ℝ) (c i : I) : coeff a b c i = coeff a b i c := by
  simp only [coeff, eq_comm]

omit [Fintype I] [DecidableEq I] in
theorem cancel_phase {w : I → I → ℂ} (flat : Flat w) (j i : I) :
    star (w j i) * w j i = 1 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, flat j i]
  norm_num

theorem component {w : I → I → ℂ} (flat : Flat w) (a b : ℝ) (j c i k : I) :
    star (kraus w a b j c i) * kraus w a b j c k =
    ((z I^2 * coeff a b c i * coeff a b c k : ℝ) : ℂ) * (star (w j i) * w j k) := by
  simp only [kraus, star_mul, Complex.star_def, starRingEnd_self_apply, Complex.conj_ofReal,
    Complex.ofReal_mul, Complex.ofReal_pow]
  have eq := cancel_phase flat j c
  rw [Complex.star_def] at eq
  linear_combination ((z I : ℂ)^2 * (coeff a b c i : ℂ) * (coeff a b c k : ℂ) *
    (starRingEnd ℂ) (w j i) * w j k) * eq

/-- Completeness on all inputs, including off-diagonal matrix elements. -/
theorem instrument [Nonempty I] {w : I → I → ℂ} (flat : Flat w) (orth : Orthogonal w)
    (a b : ℝ) (sizes : a^2 + (d I - 1)*b^2 = 1) : Complete (kraus w a b) := by
  intro i k
  rw [sum_comm]
  simp only [component flat, ← mul_sum, orth i k]
  split_ifs with e
  · subst k
    have each (c : I) :
        ((z I^2 * coeff a b c i * coeff a b c i : ℝ) : ℂ) * d I =
        ((coeff a b i c ^ 2 : ℝ) : ℂ) := by
      rw [coeff_swap, ← Complex.ofReal_mul]
      congr 1
      linear_combination (coeff a b i c)^2 * (dsq (I := I))
    simp only [each, ← Complex.ofReal_sum, coeff_sq, sizes, Complex.ofReal_one]
  · simp

theorem output_mass [Nonempty I] {w : I → I → ℂ} (flat : Flat w)
    (a b : ℝ) (j c i r : I) :
    ‖result (kraus w a b) (j,c) (i,r)‖^2 =
      if i = r then z I^2*z I^2*coeff a b c i^2 else 0 := by
  by_cases e : i = r
  · simp [result, kraus, e, Complex.norm_real, flat j, mul_pow, abs_of_pos zpos]
    ring
  · simp [result, e]

omit [DecidableEq I] in
theorem copies [Nonempty I] (t : ℝ) :
    (∑ _ : I, ∑ _ : I, z I^2*z I^2*t) = t := by
  simp only [sum_const, card_univ, nsmul_eq_mul]
  change d I * (d I * (z I^2*z I^2*t)) = t
  linear_combination (d I * z I ^ 2 + 1)*t * (dsq (I := I))

theorem normalized [Nonempty I] {w : I → I → ℂ} (flat : Flat w)
    (a b : ℝ) (sizes : a^2 + (d I - 1)*b^2 = 1) :
    UnitOutput (result (kraus w a b)) := by
  simp only [UnitOutput, keeps, weight, Fintype.sum_prod_type, output_mass flat,
    sum_ite_eq, mem_univ, if_true, ← mul_sum, coeff_sq, sizes]
  simpa only [← mul_sum] using copies (I := I) 1

theorem survives [Nonempty I] {w : I → I → ℂ} (flat : Flat w)
    (a b : ℝ) : survival Prod.snd (result (kraus w a b)) = a^2 := by
  simp only [survival, keeps, weight, matchSet, sum_filter, Fintype.sum_prod_type,
    output_mass flat, ← ite_sum_zero, sum_ite_eq, mem_univ, sum_ite_eq',
    coeff, ↓reduceIte]
  exact copies (a^2)

theorem contraction {w : I → I → ℂ} (flat : Flat w) (a b : ℝ) (j c : I) :
    (∑ ir, star (target w j ir) * result (kraus w a b) (j,c) ir) =
      ((z I^3 * (a+(d I-1)*b) : ℝ) : ℂ) * star (w j c) := by
  have term (i r : I) :
      star (target w j (i,r)) * result (kraus w a b) (j,c) (i,r) =
      if i = r then ((z I^3 * coeff a b c i : ℝ) : ℂ) * star (w j c) else 0 := by
    by_cases h : i = r
    · simp only [target, result, h, if_true, kraus, star_mul, Complex.star_def, Complex.conj_ofReal,
        Complex.ofReal_mul, Complex.ofReal_pow]
      have eq := cancel_phase flat j r
      rw [Complex.star_def] at eq
      linear_combination (z I : ℂ)^3 * (coeff a b c r : ℂ) * (starRingEnd ℂ) (w j c) * eq
    · simp [target, result, h]
  simp only [Fintype.sum_prod_type, term, sum_ite_eq, mem_univ, if_true, ← sum_mul,
    ← Complex.ofReal_sum, ← mul_sum, coeff_sum]

theorem achieves [Nonempty I] {w : I → I → ℂ} (flat : Flat w) (a b : ℝ) :
    score w Prod.fst (result (kraus w a b)) = (a+(d I-1)*b)^2 / d I := by
  rw [score, pass, Fintype.sum_prod_type]
  simp only [contraction flat,
      norm_mul, norm_star, flat _ _, mul_one]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have eq : (z I^3 * (a+(d I-1)*b))^2 =
      z I^2 * z I^2 * ((a+(d I-1)*b)^2 / d I) := by
    rw [div_eq_mul_one_div, ← scaled]
    ring
  simp only [eq]
  exact copies _

theorem settings {D s : ℝ} (hD : 1 < D) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (Real.sqrt s)^2 + (D-1)*(Real.sqrt ((1-s)/(D-1)))^2 = 1 ∧
    (Real.sqrt s + (D-1)*Real.sqrt ((1-s)/(D-1)))^2 / D = bound (1/D) s := by
  have h := sub_pos.mpr hD
  have h0 : 0 < D := by linarith
  have t := sub_nonneg.mpr hs.2
  constructor
  · rw [Real.sq_sqrt hs.1, Real.sq_sqrt (div_nonneg t h.le), mul_div_cancel₀ _ h.ne']
    ring
  have r : (D-1)*Real.sqrt ((1-s)/(D-1)) = Real.sqrt ((D-1)*(1-s)) := by
    rw [Real.sqrt_div t, Real.sqrt_mul h.le]
    have k := Real.sqrt_pos.mpr h
    field_simp
    rw [Real.sq_sqrt h.le, mul_comm]
  have a : 1/D*s = s/D := by ring
  have b : (1-1/D)*(1-s) = (D-1)*(1-s)/D := by field_simp
  rw [r, bound, a, b, Real.sqrt_div hs.1, Real.sqrt_div (mul_nonneg h.le t),
    ← add_div, div_pow, Real.sq_sqrt h0.le]

/-- Every sector survival value in [0,1] is realized by a complete
clock-only instrument that attains the upper bound on the score. -/
theorem realize [Nonempty I] {w : I → I → ℂ} (flat : Flat w) (orth : Orthogonal w)
    (hd : 1 < d I) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∃ K, Complete K ∧ UnitOutput (result K) ∧ survival Prod.snd (result K) = s ∧
      score w Prod.fst (result K) = bound (1 / d I) s := by
  obtain ⟨ok, target_eq⟩ := settings hd hs
  refine ⟨_, instrument flat orth _ _ ok, normalized flat _ _ ok, ?_, ?_⟩
  · rw [survives flat, Real.sq_sqrt hs.1]
  · rw [achieves flat, target_eq]

/-- The optimal survival at a required high score F is attained with
score exactly F. The converse for arbitrary outputs is survival_le. -/
theorem optimum [Nonempty I] {w : I → I → ℂ} (flat : Flat w) (orth : Orthogonal w)
    (hd : 1 < d I) {F : ℝ} (hF : F ∈ Set.Icc (1 / d I) 1) :
    ∃ K, Complete K ∧ UnitOutput (result K) ∧
      survival Prod.snd (result K) = bound (1 / d I) F ∧
      score w Prod.fst (result K) = F := by
  have hp := baseline (I := I)
  simpa only [involution hp.1 hF.1 hF.2] using
    realize flat orth hd (unit_interval hp.1 hp.2 (hp.1.trans hF.1) hF.2)

end
end PairedTest

import TorusCanonicalTestingLower
import TorusCanonicalTestingUpper

/-! # Finite-sample confidence and necessary sample size -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Trials
open scoped Classical
variable {ι : Type*} {n : ℕ} {p : ι → ℝ} {ε : ℝ}
variable [Fintype ι] {q : ι → ℝ} {m e : ℝ}

/-- A convenient form over the full range of confidence levels at least 3/4. -/
theorem confidence_factor (he : 0 < e) (hf : e ≤ 1/4) :
    Real.log (1/e) / 2 ≤ Real.log (1 + (1-2*e)^2/(e*(1-e))) := by
  have hex : 0 < 1-e := by linarith only [hf]
  have h₁ : 1/e ≤ (1/(2*e))^2 := by
    field_simp
    linarith only [hf]
  have h₂ : 1/(2*e) ≤ 1 + (1-2*e)^2/(e*(1-e)) := by
    field_simp
    linarith only [mul_nonneg (show 0 ≤ 1-2*e by linarith only [hf])
      (show 0 ≤ 1-3*e by linarith only [hf])]
  have hlog := Real.log_le_log (by positivity) h₁
  rw [Real.log_pow,Nat.cast_ofNat] at hlog
  exact (show Real.log (1/e)/2 ≤ Real.log (1/(2*e)) by linarith only [hlog]).trans
    (Real.log_le_log (by positivity) h₂)

/-- Two disjoint sets of successful outputs of a randomized decoder.
No restriction is imposed on how the decoder uses the order of trials. -/
theorem testing_scores (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (hq : ∑ i, q i = 1)
    (hm : 0 < m) (hmin : ∀ i, m ≤ q i) (hclose : ∀ i, |p i - q i| ≤ ε)
    {d d' : Record ι n → ℝ} (hd : ∀ a, 0 ≤ d a) (hd' : ∀ a, 0 ≤ d' a)
    (hsep : ∀ a, d a + d' a ≤ 1) (he : 0 < e) (hf : e < 1/2)
    (hP : 1-e ≤ ∑ a, weight p a * d a) (hQ : 1-e ≤ ∑ a, weight q a * d' a) :
    m * Real.log (1 + (1-2*e)^2/(e*(1-e))) ≤ (Fintype.card ι:ℝ) * n * ε^2 := by
  refine testing hp h1 hq hm hmin hclose (fun a => ⟨hd a,by linarith only [hd' a,hsep a]⟩)
    he hf hP ?_
  have h : ∑ a, weight q a * d a + ∑ a, weight q a * d' a ≤ 1 := by
    rw [← Finset.sum_add_distrib]
    refine le_trans ?_ (weight_sum hq n).le
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← mul_add]
    exact mul_le_of_le_one_right (weight_nonneg (fun i => hm.le.trans (hmin i)) a) (hsep a)
  linarith only [h,hQ]

/-- Lower bound given only two failure probabilities and disjoint success sets. -/
theorem testing_decoder (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (hq : ∑ i, q i = 1)
    (hm : 0 < m) (hmin : ∀ i, m ≤ q i) (hclose : ∀ i, |p i - q i| ≤ ε)
    {bad bad' : Record ι n → Prop} (hsep : ∀ a, bad a ∨ bad' a)
    (he : 0 < e) (hf : e < 1/2) (hP : risk p bad ≤ e) (hQ : risk q bad' ≤ e) :
    m * Real.log (1 + (1-2*e)^2/(e*(1-e))) ≤ (Fintype.card ι:ℝ) * n * ε^2 := by
  refine testing_event (S:=Finset.univ.filter (fun a => ¬ bad a)) hp h1 hq hm hmin hclose
    he hf ?_ ?_
  · have hn := weight_sum h1 n
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ bad] at hn
    unfold risk mass at hP
    unfold mass
    linarith only [hn,hP]
  · refine le_trans ?_ hQ
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.monotone_filter_right _ (fun a h => (hsep a).resolve_left h))
      (fun a _ _ => weight_nonneg (fun i => hm.le.trans (hmin i)) a)

/-- Separation by twice the target error suffices when ties count as failure. -/
theorem testing_accuracy (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (hq : ∑ i, q i = 1)
    (hm : 0 < m) (hmin : ∀ i, m ≤ q i) (hclose : ∀ i, |p i - q i| ≤ ε)
    {Θ : Type*} [PseudoMetricSpace Θ] {s t : Θ} {δ : ℝ} (hsep : 2*δ ≤ dist s t)
    (he : 0 < e) (hf : e ≤ 1/4) (decode : Record ι n → Θ)
    (hP : risk p (fun a => δ ≤ dist (decode a) s) ≤ e)
    (hQ : risk q (fun a => δ ≤ dist (decode a) t) ≤ e) :
    m * (Real.log (1/e) / 2) ≤ (Fintype.card ι:ℝ) * n * ε^2 := by
  refine (mul_le_mul_of_nonneg_left (confidence_factor he hf) hm.le).trans
    (testing_decoder hp h1 hq hm hmin hclose ?_ he (by linarith only [hf]) hP hQ)
  intro a
  have h := hsep.trans (dist_triangle s (decode a) t)
  rw [dist_comm s] at h
  exact or_iff_not_imp_left.mpr fun h' => by linarith only [h,not_le.mp h']

/-- Concrete sufficient sample count for confidence 1-e. The discrepancy
δ is allowed to include a deterministic error in the physical detector. -/
theorem hoeffding_size (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (hn : 0 < n)
    (hε : 0 < ε) {δ : ℝ} (hq : ∀ i, |p i-q i| ≤ δ)
    {bad : Record ι n → Prop} (hs : ∀ a, (∀ i, |empirical a i-q i| < ε+δ) → ¬ bad a)
    (he : 0 < e) (hn' : Real.log (2 * (Fintype.card ι:ℝ) / e) ≤ 2*(n:ℝ)*ε^2) :
    risk p bad ≤ e := by
  refine (hoeffding_near hp h1 hn hε hq hs).trans ?_
  have hι : 0 < Fintype.card ι := by
    by_contra! hz
    have := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hz)
    simp at h1
  have hh := (Real.log_le_iff_le_exp (by positivity)).mp hn'
  rw [neg_mul,neg_mul,Real.exp_neg,← div_eq_mul_inv]
  rw [div_le_iff₀ he,mul_comm _ e] at hh
  exact (div_le_iff₀ (Real.exp_pos _)).mpr hh

#print axioms confidence_factor
#print axioms testing_scores
#print axioms testing_decoder
#print axioms testing_accuracy
#print axioms hoeffding_size
end ADM.Quantum.Osgood.Quadratic.Canonical.Trials

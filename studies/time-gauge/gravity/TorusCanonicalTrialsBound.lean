import TorusCanonicalTrialsVariance

/-! # One threshold controls all coordinates and arbitrary decoding events -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Trials
open scoped Classical
variable {ι : Type*} {n : ℕ} {p : ι → ℝ} {ε : ℝ}
variable [Fintype ι]

/-- All strict coordinate inequalities are required. Equality with the
threshold may therefore count as a failure. -/
theorem precise (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (hn : 0 < n)
    (he : 0 < ε) {S : Finset (Record ι n)}
    (hs : ∀ a, (∀ i, |empirical a i - p i| < ε) → a ∉ S) :
    mass p S ≤ (1 - ∑ i, (p i)^2) / ((n:ℝ) * ε^2) := by
  rw [div_mul_eq_div_div]
  apply (le_div_iff₀ (sq_pos_of_pos he)).mpr
  rw [← total_variance h1 hn,mass,Finset.sum_mul]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun a _ _ => mul_nonneg (weight_nonneg hp a)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  refine Finset.sum_le_sum fun a ha => ?_
  have hbad : ¬ ∀ i, |empirical a i - p i| < ε := fun h => hs a h ha
  obtain ⟨i,hi⟩ := not_forall.mp hbad
  refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg hp a)
  have hb := pow_le_pow_left₀ he.le (le_of_not_gt hi) 2
  rw [sq_abs] at hb
  exact hb.trans (Finset.single_le_sum (f:=fun j => (empirical a j - p j)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))

theorem bound (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (hn : 0 < n)
    (he : 0 < ε) {S : Finset (Record ι n)}
    (hs : ∀ a, (∀ i, |empirical a i - p i| < ε) → a ∉ S) :
    mass p S ≤ 1 / ((n:ℝ) * ε^2) :=
  (precise hp h1 hn he hs).trans (div_le_div_of_nonneg_right
    (sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity))

def risk (p : ι → ℝ) (bad : Record ι n → Prop) : ℝ :=
  mass p (Finset.univ.filter bad)

/-- Any decision rule on the entire record, including its ordering. -/
theorem decoder (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (hn : 0 < n)
    (he : 0 < ε) {bad : Record ι n → Prop}
    (hs : ∀ a, (∀ i, |empirical a i - p i| < ε) → ¬ bad a) :
    risk p bad ≤ 1 / ((n:ℝ) * ε^2) := by
  refine bound hp h1 hn he ?_
  exact fun a ha h => hs a ha (Finset.mem_filter.mp h).2

theorem close_iff (he : 0 < ε) (a : Record ι n) (p : ι → ℝ) :
    ‖empirical a - p‖ < ε ↔ ∀ i, |empirical a i - p i| < ε := by
  rw [pi_norm_lt_iff he]
  simp only [Pi.sub_apply,Real.norm_eq_abs]

/-- The bad event is closed in the empirical vector, so ties are included. -/
theorem concentration (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (hn : 0 < n)
    (he : 0 < ε) :
    risk p (fun a : Record ι n => ε ≤ ‖empirical a - p‖) ≤ 1 / ((n:ℝ) * ε^2) :=
  decoder hp h1 hn he fun a ha => not_le.mpr ((close_iff he a p).mpr ha)

/-- If the finite physical law is within δ of a reference law, the remaining
sampling tolerance is ε. No asymptotic schedule enters this estimate. -/
theorem decoder_near (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (hn : 0 < n)
    (he : 0 < ε) {q : ι → ℝ} {δ : ℝ} (hq : ∀ i, |p i - q i| ≤ δ)
    {bad : Record ι n → Prop}
    (hs : ∀ a, (∀ i, |empirical a i - q i| < ε + δ) → ¬ bad a) :
    risk p bad ≤ 1 / ((n:ℝ) * ε^2) := by
  refine decoder hp h1 hn he fun a ha => hs a fun i => ?_
  exact (abs_sub_le _ (p i) _).trans_lt (add_lt_add_of_lt_of_le (ha i) (hq i))

#print axioms precise
#print axioms bound
#print axioms decoder
#print axioms concentration
#print axioms decoder_near
end ADM.Quantum.Osgood.Quadratic.Canonical.Trials

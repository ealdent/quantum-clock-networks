import ConeReadFinite

/-! # A single empirical threshold probability

The indicator trials can live on any probability space. Equal marginals
and factorization of each pair suffice for the second-moment estimate. -/
noncomputable section
namespace ADM.Cone.Volume.Read.Trials
open MeasureTheory Set
set_option maxHeartbeats 950000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {N : ℕ} {E : Fin N → Set Ω} {p : ℝ}

def hit (E : Fin N → Set Ω) (i : Fin N) : Ω → ℝ := (E i).indicator 1

def average (E : Fin N → Set Ω) (ω : Ω) : ℝ := (∑ i, hit E i ω) / (N:ℝ)

theorem average_measurable (hm : ∀ i, MeasurableSet (E i)) : Measurable (average E) :=
  (Finset.measurable_sum _ fun i _ => measurable_one.indicator (hm i)).div_const _

/-- Each event has probability p and each pair of distinct events probability p². -/
structure Bernoulli (μ : Measure Ω) (E : Fin N → Set Ω) (p : ℝ) : Prop where
  measurable : ∀ i, MeasurableSet (E i)
  marginal : ∀ i, μ.real (E i) = p
  pair : ∀ i j, i ≠ j → μ.real (E i ∩ E j) = p^2

def center (E : Fin N → Set Ω) (p : ℝ) (i : Fin N) (ω : Ω) := hit E i ω - p

omit [MeasurableSpace Ω] in
private theorem expansion (E : Fin N → Set Ω) (p : ℝ) (i j : Fin N) :
    (fun ω => center E p i ω * center E p j ω) =
      fun ω => (E i ∩ E j).indicator (1 : Ω → ℝ) ω - p * hit E i ω - p * hit E j ω + p^2 := by
  funext ω
  by_cases a : ω ∈ E i <;> by_cases b : ω ∈ E j <;>
    simp [center, hit, a, b] <;> ring

theorem Bernoulli.product (h : Bernoulli μ E p) (i j : Fin N) :
    Integrable (fun ω => center E p i ω * center E p j ω) μ ∧
      (∫ ω, center E p i ω * center E p j ω ∂μ) = if i = j then p - p^2 else 0 := by
  have hs := (h.measurable i).inter (h.measurable j)
  have hab : Integrable ((E i ∩ E j).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hs
  have ht (k : Fin N) : Integrable (hit E k) μ :=
    (integrable_const (1 : ℝ)).indicator (h.measurable k)
  have hu (k : Fin N) : (∫ ω, hit E k ω ∂μ) = p :=
    (integral_indicator_one (h.measurable k)).trans (h.marginal k)
  have h₁ := hab.sub' ((ht i).const_mul p)
  have h₂ := h₁.sub' ((ht j).const_mul p)
  rw [expansion]
  refine ⟨h₂.add (integrable_const (p^2)),?_⟩
  rw [integral_add h₂ (integrable_const _), integral_sub h₁ ((ht j).const_mul p),
    integral_sub hab ((ht i).const_mul p), integral_const_mul, integral_const_mul,
    integral_indicator_one hs, hu, hu, integral_const, measureReal_univ_eq_one, one_smul]
  by_cases he : i = j
  · subst j
    rw [inter_self, h.marginal, if_pos rfl]
    ring
  · rw [h.pair i j he, if_neg he]
    ring

omit [MeasurableSpace Ω] in
private theorem total_sq (E : Fin N → Set Ω) (p : ℝ) :
    (fun ω => (∑ i, center E p i ω)^2) =
    fun ω => ∑ i, ∑ j, center E p i ω * center E p j ω := by
  funext ω
  simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]

theorem Bernoulli.variance (h : Bernoulli μ E p) :
    Integrable (fun ω => (∑ i, center E p i ω)^2) μ ∧
      (∫ ω, (∑ i, center E p i ω)^2 ∂μ) = (N:ℝ) * (p-p^2) := by
  have hi (i : Fin N) : Integrable (fun ω => ∑ j, center E p i ω * center E p j ω) μ :=
    integrable_finset_sum _ fun j _ => (h.product i j).1
  have he (i : Fin N) :
      (∫ ω, ∑ j, center E p i ω * center E p j ω ∂μ) = p - p^2 := by
    rw [integral_finset_sum _ fun j _ => (h.product i j).1]
    simp only [fun j => (h.product i j).2]
    simp
  rw [total_sq]
  refine ⟨integrable_finset_sum _ (fun i _ => hi i),?_⟩
  rw [integral_finset_sum _ fun i _ => hi i]
  simp [he, mul_sub]

theorem Bernoulli.error_bound (h : Bernoulli μ E p) (hN : 0 < N)
    {ε : ℝ} (he : 0 < ε) :
    μ.real {ω | ε < |p - average E ω|} ≤ 1/(4 * (N:ℝ) * ε^2) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have ht : 0 < ((N:ℝ) * ε)^2 := by positivity
  have hs : {ω | ε < |p - average E ω|} ⊆
      {ω | ((N:ℝ)*ε)^2 ≤ (∑ i, center E p i ω)^2} := by
    intro ω hω
    change ε < |p - average E ω| at hω
    have a : (∑ i, center E p i ω) = (N:ℝ) * (average E ω - p) := by
      simp only [center, average, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
    change ((N:ℝ)*ε)^2 ≤ (∑ i, center E p i ω)^2
    rw [a, mul_pow, mul_pow, ← sq_abs (average E ω - p), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hω.le _) (sq_nonneg _)
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => sq_nonneg (∑ i, center E p i ω))
    h.variance.1 (((N:ℝ)*ε)^2)
  rw [h.variance.2] at hmark
  refine (measureReal_mono (μ := μ) hs).trans ?_
  apply (mul_le_mul_iff_right₀ ht).mp
  refine hmark.trans ?_
  rw [show ((N:ℝ)*ε)^2 * (1/(4 * (N:ℝ) * ε^2)) = (N:ℝ) * (1/4) by field_simp]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (p-1/2)]) hn.le

#print axioms Bernoulli.variance
#print axioms Bernoulli.error_bound
end ADM.Cone.Volume.Read.Trials

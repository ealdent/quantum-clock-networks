import OscillatorMixTangent

/-! # The support bound requires no prior integrability of the variance -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Mix
open TorusSpace Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology NNReal
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2200


variable {κ t b : ℝ} {μ : Measure ℝ≥0} [IsProbabilityMeasure μ]

def deficit (b : ℝ) (s : ℝ≥0) := max (b-(s:ℝ)) 0

theorem integrable_deficit (hb : 0 ≤ b) : Integrable (deficit b) μ := by
  refine (integrable_const b).mono' (show Continuous (deficit b) by unfold deficit; fun_prop
    ).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ s.property) hb

theorem integrable_damped (ht : 0 < t) (hb : 0 ≤ b) :
    Integrable (fun s : ℝ≥0 => weight t s*((s:ℝ)-b)) μ := by
  refine (integrable_const (1/t + b)).mono' ?_ (Eventually.of_forall fun s => ?_)
  · exact (show Continuous (fun s : ℝ≥0 => weight t s*((s:ℝ)-b)) by
      unfold weight; fun_prop).aestronglyMeasurable
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (weight_pos t s)]
  have hv := abs_sub (s:ℝ) b
  rw [abs_of_nonneg (show 0 ≤ (s:ℝ) from s.property),abs_of_nonneg hb] at hv
  refine (mul_le_mul_of_nonneg_left hv (weight_pos _ _).le).trans ?_
  rw [mul_add,mul_comm (weight t s) (s:ℝ)]
  exact add_le_add (decay ht) (mul_le_of_le_one_left hb (weight_le ht.le _))

theorem damp_bound (ht : 0 < t) (b : ℝ) (s : ℝ≥0) :
    Real.exp (t*b) * (weight t s*((s:ℝ)-b)) ≤ 1/t - deficit b s := by
  rw [weight,←mul_assoc,←Real.exp_add,
    show t*b + -t*(s:ℝ) = -t*((s:ℝ)-b) by ring,mul_comm (Real.exp _)]
  rcases le_total b (s:ℝ) with h|h
  · rw [deficit,max_eq_right (sub_nonpos.mpr h),sub_zero]
    exact decay ht
  · rw [deficit,max_eq_left (sub_nonneg.mpr h)]
    have hs := sub_nonpos.mpr h
    have he := Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ht.le) hs)
    have hh := mul_le_mul_of_nonpos_left he hs
    linarith [one_div_pos.mpr ht]

theorem support (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → 0 ≤ ∫ s : ℝ≥0, weight t s*((s:ℝ)-b) ∂μ) :
    ∀ᵐ s : ℝ≥0 ∂μ, b ≤ s := by
  have hi := integrable_deficit (μ:=μ) hb
  have ht (t : ℝ) (ht : 0 < t) : (∫ s, deficit b s ∂μ) ≤ 1/t := by
    have h₁ := (integrable_damped (μ:=μ) ht hb).const_mul (Real.exp (t*b))
    have h₂ := (integrable_const (μ:=μ) (1/t)).sub hi
    have e := integral_mono h₁ h₂ (damp_bound ht b)
    simp only [Pi.sub_apply,integral_const_mul,integral_sub (integrable_const _) hi] at e
    simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at e
    exact sub_nonneg.mp ((mul_nonneg (Real.exp_pos _).le (h t ht)).trans e)
  have hz : (∫ s, deficit b s ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg (fun _ => le_max_right _ _))
    by_contra! hp
    have e := (le_div_iff₀ (show 0 < 2/(∫ s,deficit b s ∂μ) by positivity)).mp
      (ht _ (by positivity))
    rw [mul_div_cancel₀ _ hp.ne'] at e
    norm_num at e
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => le_max_right _ _) hi).mp hz
  filter_upwards [hae] with s e
  exact sub_nonpos.mp ((le_max_left _ _).trans e.le)

theorem Valid.support {m : ℝ} (h : Valid (m^2) μ) (hm : 0 < m) :
    ∀ᵐ s : ℝ≥0 ∂μ, floorVariance m ≤ s := by
  apply Mix.support (floor_pos hm).le
  intro t ht
  have hv := h.uncertainty (sq_nonneg m) ht m 1
  have e (s : ℝ≥0) : weight t s * ((s:ℝ)*m^2 + (s:ℝ)*m^2*1^2 - m*1) =
      (2*m^2)*(weight t s*((s:ℝ)-floorVariance m)) := by
    unfold floorVariance
    field_simp
    ring
  simp_rw [e,integral_const_mul] at hv
  exact nonneg_of_mul_nonneg_right hv (by positivity : 0 < 2*m^2)

theorem massless : ¬ Valid 0 μ := by
  intro h
  have he (n : ℕ) : ∀ᵐ s : ℝ≥0 ∂μ, (n:ℝ) ≤ s := by
    apply Mix.support (by positivity)
    intro t ht
    simpa only [one_pow,mul_one,mul_zero,zero_mul,add_zero,one_mul] using
      h.uncertainty le_rfl ht 1 n
  obtain ⟨s,hs⟩ := (ae_all_iff.mpr he).exists
  obtain ⟨n,hn⟩ := exists_nat_gt (s:ℝ)
  exact hn.not_ge (hs n)

theorem valid_iff (hk : 0 ≤ κ) :
    Valid κ μ ↔ 0 < κ ∧ ∀ᵐ s : ℝ≥0 ∂μ, floorVariance (Real.sqrt κ) ≤ s := by
  constructor
  · intro h
    have hp : 0 < κ := lt_of_le_of_ne hk (fun e => massless (μ:=μ) (e.symm ▸ h))
    have e : Valid ((Real.sqrt κ)^2) μ := by rwa [Real.sq_sqrt hk]
    exact ⟨hp,e.support (Real.sqrt_pos.mpr hp)⟩
  · rintro ⟨hp,hs⟩
    exact sufficient hp hs

#print axioms support
#print axioms Valid.support
#print axioms massless
#print axioms valid_iff
end ADM.Quantum.HalfFock.Oscillator.Mix

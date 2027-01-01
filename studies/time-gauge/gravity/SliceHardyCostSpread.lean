import SliceHardyCost

/-! # The rate requires frequency spread, independently of the carrier -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter Set MeasureTheory GroupLaw Gowdy.Weyl
open scoped InnerProductSpace
open Quantum.TorusAtlas (Atlas)
open Quantum.Motion (Launch)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {s c a T ε p δ : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State} (q : Launch u a j p T ε γ)
  {x : Space} (hx : ‖x‖ = 1) (hδ : 0 < δ)
  (hr : δ * Quantum.Motion.Readout.speed u a j p * (T/2) ≤
    Family.probability q (embed x) (T/4) - Family.probability q (embed x) (-(T/4)))

include hx hr in
private theorem phase_witness (e : ℝ) :
    ∃ y : Space, δ ≤ 16 * ‖y‖ ∧
      ∀ᵐ r : ℝ ∂volume, ‖fourier (embed y) r‖ ≤
        min 2 (T/2 * |r-e|) * ‖fourier (embed x) r‖ := by
  let z := phase (-(T/2) * e)
  refine ⟨_,rate_distance q hx hr (phase_norm (-(T/2) * e)),?_⟩
  simp only [map_sub,map_smul]
  filter_upwards [Lp.coeFn_sub (fourier (embed (flow (T/4) x)))
    (z • fourier (embed (flow (-(T/4)) x))),
    Lp.coeFn_smul z (fourier (embed (flow (-(T/4)) x))),
    fourier_flow (T/4) x,fourier_flow (-(T/4)) x] with r hs hm ht hu
  rw [hs,Pi.sub_apply,hm,Pi.smul_apply,smul_eq_mul,ht,hu,← mul_assoc]
  unfold z
  rw [← phase_add,← sub_mul,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (phase_distance _ _).trans_eq ?_
  rw [show -(T/4)*r - (-(T/2)*e + -(-(T/4))*r) = -(T/2)*(r-e) by ring,
    abs_mul,abs_neg,abs_of_pos (half_pos q.duration)]

include hx hr hδ in
/-- A first absolute moment about any carrier works. Raising the mean energy
by modulation alone cannot supply the requisite spread. -/
theorem rate_cost_spread (e : ℝ)
    (hi : Integrable (fun r : ℝ => |r-e| * ‖fourier (embed x) r‖^2) volume) :
    δ^2 / 256 ≤ T * (∫ r : ℝ, |r-e| * ‖fourier (embed x) r‖^2) := by
  obtain ⟨y,hd,hy⟩ := phase_witness q hx hr e
  have hl : δ^2 / 256 ≤ ‖y‖^2 := by nlinarith only [pow_le_pow_left₀ hδ.le hd 2]
  rw [← (fourier_mass y).2] at hl
  rw [← integral_const_mul]
  refine hl.trans (integral_mono_ae (fourier_mass y).1 (hi.const_mul T) ?_)
  filter_upwards [hy] with r h
  have ht := q.duration
  have h₁ := h.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
  have h₂ := h.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
  rw [sq]
  exact (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)).trans_eq (by ring)

include hx hr hδ in
/-- Even without differentiability or a finite first moment, a fixed fraction
of the spectral mass must stay outside every sufficiently narrow band. -/
theorem rate_cost_tail (e : ℝ) :
    3 * δ^2 / 4096 ≤
      ∫ r in {r : ℝ | δ/(16*T) < |r-e|}, ‖fourier (embed x) r‖^2 := by
  obtain ⟨y,hd,hy⟩ := phase_witness q hx hr e
  let f := fun r : ℝ => ‖fourier (embed x) r‖^2
  let D := {r : ℝ | δ/(16*T) < |r-e|}
  have hD : MeasurableSet D := measurableSet_lt measurable_const (by fun_prop)
  have hf : Integrable f volume := (fourier_mass x).1
  have h₁ := hf.const_mul ((δ/32)^2)
  have h₂ := (hf.indicator hD).const_mul 4
  have hi : ‖y‖^2 ≤ (δ/32)^2 * ‖x‖^2 + 4 * ∫ r in D, f r := by
    rw [← (fourier_mass y).2,← (fourier_mass x).2,← integral_indicator hD]
    change _ ≤ _ * (∫ r, f r) + 4 * ∫ r, D.indicator f r
    rw [← integral_const_mul,← integral_const_mul,← integral_add h₁ h₂]
    apply integral_mono_ae (fourier_mass y).1 (h₁.add h₂)
    filter_upwards [hy] with r h
    have hf₀ : 0 ≤ f r := sq_nonneg _
    rw [Pi.add_apply]
    by_cases hb : r ∈ D
    · rw [indicator_of_mem hb]
      have hu := h.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
      refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans ?_
      rw [mul_pow, show (2:ℝ)^2 = 4 by norm_num]
      exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) hf₀)
    · rw [indicator_of_notMem hb,mul_zero,add_zero]
      have ht := q.duration
      have hband : |r-e| ≤ δ/(16*T) := not_lt.mp hb
      have hw : T/2 * |r-e| ≤ δ/32 := by
        nlinarith only [(le_div_iff₀ (by positivity : (0:ℝ) < 16*T)).mp hband]
      have hu := h.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans hw)
        (norm_nonneg _))
      exact (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans_eq (mul_pow _ _ _)
  rw [hx] at hi
  change 3 * δ^2 / 4096 ≤ ∫ r in D, f r
  nlinarith only [hi,pow_le_pow_left₀ hδ.le hd 2]

/-- Linear cost in the energy residual about *every* real center. In particular,
choosing the mean gives the energy standard deviation. -/
theorem rate_cost_defect {v : ↥(GroupLaw.domain flow)} (hv : ‖v.val‖ = 1)
    (hrate : δ * Quantum.Motion.Readout.speed u a j p * (T/2) ≤
      Family.probability q (embed v.val) (T/4) - Family.probability q (embed v.val) (-(T/4)))
    (e : ℝ) :
    δ / 8 ≤ T * ‖energy flow v - (e:ℂ) • v.val‖ := by
  obtain ⟨y,hd,hy⟩ := phase_witness q hv hrate e
  have hu : ‖y‖ ≤ T/2 * ‖energy flow v - (e:ℂ) • v.val‖ := by
    rw [← embed.norm_map y, ← embed.norm_map (energy flow v - (e:ℂ) • v.val),
      ← fourier.norm_map (embed y), ← fourier.norm_map (embed (energy flow v - (e:ℂ) • v.val))]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hy,fourier_defect v e] with r h he
    rw [he,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
  linarith only [hd,hu]

include hx hr in
/-- Any spectral support in an interval of radius W enforces a linear
duration-bandwidth cost. There is no assumption on its central frequency. -/
theorem rate_cost_radius (e : ℝ) {W : ℝ}
    (hb : ∀ᵐ r : ℝ ∂volume, W < |r-e| → fourier (embed x) r = 0) :
    δ/8 ≤ T * W := by
  obtain ⟨y,hd,hy⟩ := phase_witness q hx hr e
  have hu : ‖y‖ ≤ T/2 * W * ‖x‖ := by
    rw [← embed.norm_map y,← embed.norm_map x,
      ← fourier.norm_map (embed y), ← fourier.norm_map (embed x)]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hy,hb] with r h he
    rcases le_or_gt |r-e| W with hk|hk
    · exact h.trans (mul_le_mul_of_nonneg_right
        ((min_le_right _ _).trans (mul_le_mul_of_nonneg_left hk (half_pos q.duration).le))
        (norm_nonneg _))
    rw [he hk,norm_zero,mul_zero] at h ⊢
    exact h
  rw [hx] at hu
  linarith only [hd,hu]

include hx hr in
/-- The band convention used by `exists_band_rate` is [1,2N+1]. -/
theorem rate_cost_band {N : ℕ} (hb : InBand N x) : δ/8 ≤ T * (N : ℝ) := by
  apply rate_cost_radius q hx hr ((N:ℝ)+1)
  filter_upwards [hb] with r h h'
  apply h
  intro hr'
  exact h'.not_ge (abs_le.mpr ⟨by linarith [hr'.1], by linarith [hr'.2]⟩)

#print axioms rate_cost_radius
#print axioms rate_cost_band
#print axioms rate_cost_defect
#print axioms rate_cost_spread
#print axioms rate_cost_tail
end ADM.Slice.Hardy

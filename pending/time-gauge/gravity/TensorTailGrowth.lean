import TensorTailFlat

/-! # Growth of the odd terms on fixed transverse gravitational directions

For each nonzero positive series parameter, all sufficiently high modes
give exponential growth, already at a fixed polarization. The k in the
outer quantifier is fixed before sending the expansion order to infinity. -/
noncomputable section
namespace ADM.Quantum.Response.Order.TensorSeries
open TorusSpace Wheeler HJ Gradient Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1100000

variable {c x : ℝ} {F : ℕ → Q → ℂ} {k : ℕ} {a b : ℝ}

theorem high_threshold (hc : c ≠ 0) (hx : 0 < x) :
    ∀ᶠ k : ℕ in atTop, 0 < k ∧ 2 < x^2 * ratio c k := by
  obtain ⟨l,hl,h⟩ := Gradient.high c hc (x^2) (by positivity)
  rw [abs_of_pos (by positivity : 0 < x^2)] at h
  filter_upwards [eventually_gt_atTop l] with k hk
  refine ⟨hl.trans hk,h.trans_lt (mul_lt_mul_of_pos_left ?_ (by positivity))⟩
  have he : (l:ℝ) < k := by exact_mod_cast hk
  unfold ratio
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ he (by positivity) (by decide)) (by norm_num)) (by positivity)

namespace Matches

theorem tensor_lower (hF : Matches c F) (hc : c ≠ 0) (hx : 0 < x) (hk : 0 < k)
    (h : a ≠ 0 ∨ b ≠ 0) (j : ℕ) :
    (x * |4*(k:ℝ)^2/c| * ((a^2+b^2)/2) * (ratio c k * (1/2))) *
      (x^2 * ratio c k * (1/2))^j ≤
      ‖(x:ℂ)^(2*j+1) * secondAt (F (2*j+1)) (polarizedMode k a b) (polarizedMode k a b)‖ := by
  have hm : 0 ≤ magnitude (j+1) := le_trans (by positivity) (mag_bounds _).1
  have hr : 0 < ratio c k := by unfold ratio; positivity
  rw [hF.tensor_odd hc hk h]
  simp only [norm_mul,norm_pow,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hx,abs_of_nonneg (by positivity : 0 ≤ (a^2+b^2)/2)]
  rw [modeCoeff,abs_mul,abs_mul,abs_pow,abs_neg,abs_of_pos hr,abs_of_nonneg hm]
  have e := mul_le_mul_of_nonneg_left (mag_bounds (j+1)).1
    (show 0 ≤ x^(2*j+1) * |4*(k:ℝ)^2/c| * (ratio c k)^(j+1) * ((a^2+b^2)/2) by positivity)
  convert e using 1
  · simp only [mul_pow,pow_succ,pow_mul]
    ring
  · ring

theorem tensor_grows (hF : Matches c F) (hc : c ≠ 0) (hx : 0 < x) (hk : 0 < k)
    (h : a ≠ 0 ∨ b ≠ 0) (hh : 2 < x^2 * ratio c k) :
    Tendsto (fun j : ℕ =>
      ‖(x:ℂ)^(2*j+1) * secondAt (F (2*j+1)) (polarizedMode k a b) (polarizedMode k a b)‖)
      atTop atTop := by
  have hr : 0 < ratio c k := by unfold ratio; positivity
  have hs : 0 < a^2+b^2 := by rcases h with h|h <;> positivity
  refine tendsto_atTop_mono (hF.tensor_lower hc hx hk h) ?_
  exact (tendsto_pow_atTop_atTop_of_one_lt
    (show 1 < x^2 * ratio c k * (1/2) by linarith)).const_mul_atTop (by positivity)

theorem high_modes (hF : Matches c F) (hc : c ≠ 0) (hx : 0 < x) :
    ∀ᶠ k : ℕ in atTop, 0 < k ∧ ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 →
      linearShifts.mkQ (polarizedMode k a b) ≠ 0 ∧
      ¬ Tendsto (fun j : ℕ => (x:ℂ)^(2*j+1) *
        secondAt (F (2*j+1)) (polarizedMode k a b) (polarizedMode k a b)) atTop (𝓝 0) := by
  filter_upwards [high_threshold hc hx] with k h
  exact ⟨h.1,fun a b hab => ⟨polarizedMode_class_ne_zero h.1 hab,
    fun he => not_tendsto_nhds_of_tendsto_atTop (hF.tensor_grows hc hx h.1 hab h.2) _ he.norm⟩⟩

theorem high_series (hF : Matches c F) (hc : c ≠ 0) (hx : 0 < x) :
    ∀ᶠ k : ℕ in atTop, 0 < k ∧ ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 →
      linearShifts.mkQ (polarizedMode k a b) ≠ 0 ∧
      ¬ Summable (fun j : ℕ => (x:ℂ)^j *
        secondAt (F j) (polarizedMode k a b) (polarizedMode k a b)) := by
  have ht : Tendsto (fun j : ℕ => 2*j+1) atTop atTop :=
    tendsto_atTop_mono (fun j : ℕ => show j ≤ 2*j+1 by omega) tendsto_id
  filter_upwards [hF.high_modes hc hx] with k h
  exact ⟨h.1,fun a b hab => ⟨(h.2 a b hab).1,
    fun hs => (h.2 a b hab).2 (hs.tendsto_atTop_zero.comp ht)⟩⟩

#print axioms high_threshold
#print axioms tensor_lower
#print axioms tensor_grows
#print axioms high_modes
#print axioms high_series
end Matches
end ADM.Quantum.Response.Order.TensorSeries

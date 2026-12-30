import Entire
import Priced

/- **The spacetime with both polarizations on the axis and far away.** On the axis the metric is the one that the quantum state gives there, and clocks run as they should. Far away the function `γ` goes to twice the energy of the state. -/
namespace Brinks
open Whirl Twisted Curvature Crosswise Surds Tempo Derived Parted Entire Priced
open Filter Topology

section state
variable {α ν : ℝ} (α0 : 0 < α) (ν0 : 0 < ν) (τ : ℝ)

theorem wide_continuous (A : ℝ) : Continuous fun ρ => wide A ρ τ := by
  unfold wide
  fun_prop

theorem wide_axis (A : ℝ) : wide A 0 τ = τ ^ 2 + A ^ 2 := by
  rw [wide, show ((0 : ℝ) ^ 2 + τ ^ 2 + A ^ 2) ^ 2 - 4 * 0 ^ 2 * τ ^ 2 = (τ ^ 2 + A ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  ring

include α0 ν0

/-- **On the axis `γ` is zero.** -/
theorem tempo_axis : Tendsto (fun ρ => tempo α ν ρ τ) (𝓝[>] 0) (𝓝 0) := by
  have β0 : 0 < α + 2 * ν := by positivity
  have u := wide_continuous τ α
  have v := wide_continuous τ (α + 2 * ν)
  have u1 : 0 < wide α 0 τ := by rw [wide_axis]; positivity
  have v1 : 0 < wide (α + 2 * ν) 0 τ := by rw [wide_axis]; positivity
  have c : ContinuousAt (fun ρ => wide α ρ τ * (wide (α + 2 * ν) ρ τ - ρ ^ 2) * (wide α ρ τ * wide (α + 2 * ν) ρ τ - ρ ^ 2 * τ ^ 2) ^ 2 / (wide (α + 2 * ν) ρ τ * (wide α ρ τ - ρ ^ 2) * ((wide α ρ τ ^ 2 - ρ ^ 2 * τ ^ 2) * (wide (α + 2 * ν) ρ τ ^ 2 - ρ ^ 2 * τ ^ 2)))) 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, zero_mul]
    positivity
  have one : wide α 0 τ * (wide (α + 2 * ν) 0 τ - 0 ^ 2) * (wide α 0 τ * wide (α + 2 * ν) 0 τ - 0 ^ 2 * τ ^ 2) ^ 2 / (wide (α + 2 * ν) 0 τ * (wide α 0 τ - 0 ^ 2) * ((wide α 0 τ ^ 2 - 0 ^ 2 * τ ^ 2) * (wide (α + 2 * ν) 0 τ ^ 2 - 0 ^ 2 * τ ^ 2))) = 1 := by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, zero_mul]
    field_simp
  have l := ((c.log (by rw [one]; exact one_ne_zero)).div_const 4).tendsto
  rw [one, Real.log_one, zero_div] at l
  exact l.mono_left nhdsWithin_le_nhds

/-- **On the axis the metric is the one of the quantum state there.** -/
theorem event_axis (a b : Bool) : Tendsto (fun ρ => event α ν a b ρ τ) (𝓝[>] 0) (𝓝 (shape α ν a b τ)) := by
  have β0 : 0 < α + 2 * ν := by positivity
  have u := wide_continuous τ α
  have v := wide_continuous τ (α + 2 * ν)
  have eu : wide α 0 τ = far α τ ^ 2 := by rw [wide_axis, far, Real.sq_sqrt (by positivity)]; ring
  have ev : wide (α + 2 * ν) 0 τ = far (α + 2 * ν) τ ^ 2 := by rw [wide_axis, far, Real.sq_sqrt (by positivity)]; ring
  have a0 := far_pos α0 τ
  have b0 := far_pos β0 τ
  have f0 := force_pos α0 ν0
  have fs := force_sq α0 ν0
  have as : far α τ ^ 2 = α ^ 2 + τ ^ 2 := Real.sq_sqrt (by positivity)
  have bs : far (α + 2 * ν) τ ^ 2 = (α + 2 * ν) ^ 2 + τ ^ 2 := Real.sq_sqrt (by positivity)
  have df : wide (α + 2 * ν) 0 τ - wide α 0 τ = force α ν ^ 2 := by rw [eu, ev, as, bs, fs]; ring
  have n1 : wide α 0 τ ≠ 0 := by rw [eu]; positivity
  have n2 : wide α 0 τ * wide (α + 2 * ν) 0 τ - 0 ^ 2 * τ ^ 2 ≠ 0 := by rw [eu, ev, zero_pow two_ne_zero, zero_mul, sub_zero]; positivity
  have m : Tendsto (fun ρ => mid α ν ρ τ) (𝓝[>] 0) (𝓝 (((α + 2 * ν) ^ 2 + τ ^ 2) / (far α τ * far (α + 2 * ν) τ))) := by
    have c : ContinuousAt (fun ρ => mid α ν ρ τ) 0 := (v.continuousAt.div u.continuousAt n1).sqrt
    have e : mid α ν 0 τ = ((α + 2 * ν) ^ 2 + τ ^ 2) / (far α τ * far (α + 2 * ν) τ) := by
      rw [mid, eu, ev, ← div_pow, Real.sqrt_sq (by positivity), ← bs]
      field_simp
    rw [← e]
    exact c.tendsto.mono_left nhdsWithin_le_nhds
  have l : Tendsto (fun ρ => lean α ν ρ τ) (𝓝[>] 0) (𝓝 ((α + 2 * ν) * force α ν / (far α τ * far (α + 2 * ν) τ))) := by
    have c0 : ContinuousAt (fun ρ => (wide (α + 2 * ν) ρ τ - wide α ρ τ) * (wide (α + 2 * ν) ρ τ - τ ^ 2) / (wide α ρ τ * wide (α + 2 * ν) ρ τ - ρ ^ 2 * τ ^ 2)) 0 := ContinuousAt.div (by fun_prop) (by fun_prop) n2
    have c : ContinuousAt (fun ρ => lean α ν ρ τ) 0 := by
      unfold lean
      exact c0.sqrt
    have e : lean α ν 0 τ = (α + 2 * ν) * force α ν / (far α τ * far (α + 2 * ν) τ) := by
      rw [lean, df, zero_pow two_ne_zero, zero_mul, sub_zero, show wide (α + 2 * ν) 0 τ - τ ^ 2 = (α + 2 * ν) ^ 2 by rw [ev, bs]; ring, eu, ev, ← mul_pow, ← mul_pow, ← div_pow, Real.sqrt_sq (by positivity)]
      ring
    rw [← e]
    exact c.tendsto.mono_left nhdsWithin_le_nhds
  have s : Tendsto (fun ρ => τ * skew α ν ρ τ) (𝓝[>] 0) (𝓝 (τ * force α ν / (far α τ * far (α + 2 * ν) τ))) := by
    have c0 : ContinuousAt (fun ρ => (wide (α + 2 * ν) ρ τ - wide α ρ τ) * (wide α ρ τ - ρ ^ 2) / (wide α ρ τ * (wide α ρ τ * wide (α + 2 * ν) ρ τ - ρ ^ 2 * τ ^ 2))) 0 := ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero n1 n2)
    have c : ContinuousAt (fun ρ => skew α ν ρ τ) 0 := by
      unfold skew
      exact c0.sqrt
    have e : skew α ν 0 τ = force α ν / (far α τ * far (α + 2 * ν) τ) := by
      rw [skew, df, zero_pow two_ne_zero, zero_mul, sub_zero, sub_zero, eu, ev, ← mul_pow, ← mul_pow, ← mul_pow, ← div_pow, Real.sqrt_sq (by positivity)]
      field_simp
    rw [mul_div_assoc, ← e]
    exact (c.tendsto.mono_left nhdsWithin_le_nhds).const_mul τ
  have near : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ := self_mem_nhdsWithin
  cases a <;> cases b
  · rw [shape, add_div]
    exact (m.add l).congr' (by filter_upwards [near] with ρ h using (event_surds α0 ν0 h τ).1.symm)
  · exact s.congr' (by filter_upwards [near] with ρ h using (event_surds α0 ν0 h τ).2.1.symm)
  · exact s.congr' (by filter_upwards [near] with ρ h using (event_surds α0 ν0 h τ).2.2.1.symm)
  · rw [shape, sub_div]
    exact (m.sub l).congr' (by filter_upwards [near] with ρ h using (event_surds α0 ν0 h τ).2.2.2.symm)

omit ν0 in
/-- Far away the two solutions differ from the square of the distance by a fixed number. -/
theorem wide_away : Tendsto (fun ρ => (wide α ρ τ)⁻¹) atTop (𝓝 0) ∧ Tendsto (fun ρ => wide α ρ τ - ρ ^ 2) atTop (𝓝 (α ^ 2)) ∧ Tendsto (fun ρ => ρ ^ 2 * (wide α ρ τ)⁻¹) atTop (𝓝 1) := by
  have sq : Tendsto (fun ρ : ℝ => ρ ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have large : Tendsto (fun ρ => wide α ρ τ) atTop atTop := tendsto_atTop_mono' _ (by filter_upwards [eventually_gt_atTop 0] with ρ h using (wide_far α0 h τ).le) sq
  have inv := tendsto_inv_atTop_zero.comp large
  have gap : Tendsto (fun ρ => wide α ρ τ - ρ ^ 2) atTop (𝓝 (α ^ 2)) := by
    have : Tendsto (fun ρ => α ^ 2 / (1 - τ ^ 2 * (wide α ρ τ)⁻¹)) atTop (𝓝 (α ^ 2 / (1 - τ ^ 2 * 0))) := tendsto_const_nhds.div (tendsto_const_nhds.sub (inv.const_mul _)) (by norm_num)
    rw [mul_zero, sub_zero, div_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with ρ h
    have w := wide_pos α0 h τ
    have l := sub_pos.mpr (wide_late α0 h τ)
    have q := wide_square α0 τ ρ
    have e : 1 - τ ^ 2 * (wide α ρ τ)⁻¹ = (wide α ρ τ - τ ^ 2) / wide α ρ τ := by field_simp
    rw [e, div_div_eq_mul_div, div_eq_iff l.ne', ← q]
  refine ⟨inv, gap, ?_⟩
  have : Tendsto (fun ρ => 1 - (wide α ρ τ - ρ ^ 2) * (wide α ρ τ)⁻¹) atTop (𝓝 (1 - α ^ 2 * 0)) := tendsto_const_nhds.sub (gap.mul inv)
  rw [mul_zero, sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ρ h
  have w := (wide_pos α0 h τ).ne'
  field_simp
  ring

/-- **Far away `γ` goes to twice the energy of the state.** So the angle that is missing there is given by the energy. -/
theorem tempo_far : Tendsto (fun ρ => tempo α ν ρ τ) atTop (𝓝 (2 * worth α ν)) := by
  have β0 : 0 < α + 2 * ν := by positivity
  obtain ⟨iu, gu, ru⟩ := wide_away α0 τ
  obtain ⟨iv, gv, rv⟩ := wide_away β0 τ
  have O : Tendsto (fun ρ => 1 - τ ^ 2 * (ρ ^ 2 * (wide α ρ τ)⁻¹ * (wide (α + 2 * ν) ρ τ)⁻¹)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub ((ru.mul iv).const_mul (τ ^ 2))
  have P : Tendsto (fun ρ => 1 - τ ^ 2 * (ρ ^ 2 * (wide α ρ τ)⁻¹ * (wide α ρ τ)⁻¹)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub ((ru.mul iu).const_mul (τ ^ 2))
  have Q : Tendsto (fun ρ => 1 - τ ^ 2 * (ρ ^ 2 * (wide (α + 2 * ν) ρ τ)⁻¹ * (wide (α + 2 * ν) ρ τ)⁻¹)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub ((rv.mul iv).const_mul (τ ^ 2))
  have all := ((gv.div gu (by positivity)).mul (rv.div ru one_ne_zero)).mul ((O.pow 2).div (P.mul Q) (by norm_num))
  have l := ((Real.continuousAt_log (by positivity : (α + 2 * ν) ^ 2 / α ^ 2 * (1 / 1) * (1 ^ 2 / (1 * 1)) ≠ 0)).tendsto.comp all).div_const 4
  have e : Real.log ((α + 2 * ν) ^ 2 / α ^ 2 * (1 / 1) * (1 ^ 2 / (1 * 1))) / 4 = 2 * worth α ν := by
    rw [show (α + 2 * ν) ^ 2 / α ^ 2 * (1 / 1) * (1 ^ 2 / (1 * 1)) = ((α + 2 * ν) / α) ^ 2 by ring, Real.log_pow, worth]
    push_cast
    ring
  rw [e] at l
  refine l.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ρ h
  obtain ⟨u0, v0, p, q, o, f, g, -, -, -⟩ := all_pos α0 ν0 h τ
  rw [tempo]
  simp only [Function.comp, Pi.div_apply]
  congr 2
  have e1 : 1 - τ ^ 2 * (ρ ^ 2 * (wide α ρ τ)⁻¹ * (wide (α + 2 * ν) ρ τ)⁻¹) = (wide α ρ τ * wide (α + 2 * ν) ρ τ - ρ ^ 2 * τ ^ 2) / (wide α ρ τ * wide (α + 2 * ν) ρ τ) := by field_simp
  have e2 : 1 - τ ^ 2 * (ρ ^ 2 * (wide α ρ τ)⁻¹ * (wide α ρ τ)⁻¹) = (wide α ρ τ ^ 2 - ρ ^ 2 * τ ^ 2) / wide α ρ τ ^ 2 := by field_simp
  have e3 : 1 - τ ^ 2 * (ρ ^ 2 * (wide (α + 2 * ν) ρ τ)⁻¹ * (wide (α + 2 * ν) ρ τ)⁻¹) = (wide (α + 2 * ν) ρ τ ^ 2 - ρ ^ 2 * τ ^ 2) / wide (α + 2 * ν) ρ τ ^ 2 := by field_simp
  rw [e1, e2, e3]
  generalize wide α ρ τ ^ 2 - ρ ^ 2 * τ ^ 2 = P' at *
  generalize wide (α + 2 * ν) ρ τ ^ 2 - ρ ^ 2 * τ ^ 2 = Q' at *
  generalize wide α ρ τ * wide (α + 2 * ν) ρ τ - ρ ^ 2 * τ ^ 2 = O' at *
  field_simp
end state

#print axioms wide_continuous
#print axioms wide_axis
#print axioms tempo_axis
#print axioms event_axis
#print axioms wide_away
#print axioms tempo_far
end Brinks

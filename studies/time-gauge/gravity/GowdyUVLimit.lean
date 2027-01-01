import GowdyUVCriterion

/-!
# Nonzero limiting particle coefficient at the initial reference

With ρ = s the two terms of the off-diagonal coefficient combine
to give a nonoscillatory limit for its squared modulus. This is
stronger than the two-frequency obstruction for a generic fixed ρ.
-/

noncomputable section
namespace ADM.Gowdy.UV
open Real Filter
open scoped Topology
set_option maxHeartbeats 1000000

private theorem small_product {f g : ℕ → ℝ} {C : ℝ}
    (h : Tendsto f atTop (𝓝 0)) (hg : ∀ n, |g n| ≤ C) :
    Tendsto (fun n => f n * g n) atTop (𝓝 0) := by
  apply h.zero_mul_isBoundedUnder_le
  exact isBoundedUnder_of_eventually_le (a := C) (Eventually.of_forall fun n =>
    by simpa only [Function.comp_apply, Real.norm_eq_abs] using hg n)

private theorem small_square {f g : ℕ → ℝ} {C : ℝ}
    (h : Tendsto (fun n => f n - g n) atTop (𝓝 0)) (hg : ∀ n, |g n| ≤ C) :
    Tendsto (fun n => f n ^ 2 - g n ^ 2) atTop (𝓝 0) := by
  have e := (h.mul h).add ((small_product h hg).const_mul 2)
  simp only [mul_zero,add_zero] at e
  exact e.congr' (Eventually.of_forall fun n => by ring)

variable {s t : ℝ}

theorem real_limit (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun n => realPart (scaled (freq n) s t) (freq n) s t -
      (s-t)*(scaled (freq n) s t).a) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun n => real_error (freq_ge n) hs ht)
    (tendsto_const_nhds.div_atTop freq_tendsto)

theorem imaginary_limit (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun n => imaginaryPart (scaled (freq n) s t) s (freq n) s t -
      (s-t)*(scaled (freq n) s t).b) atTop (𝓝 0) := by
  let M := fun n => scaled (freq n) s t
  have h : Tendsto (fun n => (M n).c + (M n).b) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun n => (M n).beta_imag)
      (by simpa using ((scaled_square hs ht).tends_zero.const_mul 2))
  have hv : Tendsto (fun n => 1/freq n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop freq_tendsto
  have ha := small_product hv (fun n => (entry_bound (freq_ge n) hs ht).1)
  have hd := small_product hv (fun n => (entry_bound (freq_ge n) hs ht).2.2.2)
  have hvv := hv.mul hv
  rw [mul_zero] at hvv
  have hb := small_product hvv (fun n => (entry_bound (freq_ge n) hs ht).2.1)
  have e := ((h.const_mul t).add (((hd.const_mul t).sub (ha.const_mul s)).div_const (2*s))).sub
    (hb.div_const (4*s))
  simp only [mul_zero,sub_zero,zero_div,add_zero] at e
  refine e.congr' (Eventually.of_forall fun n => ?_)
  unfold M imaginaryPart
  have hk := freq_pos n
  field_simp
  ring

theorem initial_reference_limit (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun n => ‖(raw s (freq n) s t).beta‖ ^ 2) atTop (𝓝 ((s-t)^2/(4*s*t))) := by
  have ha := small_square (real_limit hs ht) (C := |s-t| * sizeBound (min s t)) (fun n => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (entry_bound (freq_ge n) hs ht).1 (abs_nonneg _))
  have hb := small_square (imaginary_limit hs ht) (C := |s-t| * sizeBound (min s t)) (fun n => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (entry_bound (freq_ge n) hs ht).2.1 (abs_nonneg _))
  have e := ((ha.add hb).add ((position_limit hs ht).const_mul ((s-t)^2))).div_const (4*s*t)
  rw [zero_add,zero_add,mul_one] at e
  refine e.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [raw_beta_sq hs (freq_pos n) hs ht, Step.position]
  ring

theorem initial_reference_lower (hs : 0 < s) (ht : 0 < t) (hne : s ≠ t) :
    ∀ᶠ n in atTop, (s-t)^2/(8*s*t) < ‖(raw s (freq n) s t).beta‖ ^ 2 := by
  apply (initial_reference_limit hs ht).eventually
  apply lt_mem_nhds
  exact div_lt_div_of_pos_left (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by positivity)
    (by nlinarith [mul_pos hs ht])

#print axioms real_limit
#print axioms imaginary_limit
#print axioms initial_reference_limit
#print axioms initial_reference_lower

end ADM.Gowdy.UV

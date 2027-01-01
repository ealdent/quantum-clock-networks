import ModularTime.AreaGridStability

/-! Equality precludes winding and forces the centered roots. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Grid
open Real MeasureTheory Filter Set Finset
set_option maxHeartbeats 1000000

variable {m : ℕ} {α : Type*} [MeasurableSpace α]
  {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}

theorem root_support [NeZero m] (hf : Measurable f) (hz : Cancels m μ f)
    (hi : Integrable (fun x => f x ^ 2) μ) (he : (∫ x, f x ^ 2 ∂μ) ≤ variance m) :
    ∀ᵐ x ∂μ, |f x| ≤ π ∧ miss m (f x) = 0 := by
  cases m with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ n =>
    have h := stability hf hz
    have hl := integral_mono (arc_int hf) hi (fun x => arc_square_le (f x))
    have ha := hl.trans he
    have hn : 0 ≤ (∫ x, miss (n+1) (f x) ∂μ) :=
      integral_nonneg (fun x => (miss_range _ _).1)
    have hc : (∫ x, miss (n+1) (f x) ∂μ) = 0 := by
      have hp := second_pos n
      nlinarith only [h,ha,hn,hp]
    have hx := (integral_eq_zero_iff_of_nonneg (fun x => (miss_range _ _).1)
      (miss_int (n+1) hf)).mp hc
    rw [hc,mul_zero,add_zero] at h
    have hy : (fun x => f x ^ 2 - arcSquare (f x)) =ᵐ[μ] 0 := by
      apply (integral_eq_zero_iff_of_nonneg
        (fun x => sub_nonneg.mpr (arc_square_le (f x))) (hi.sub (arc_int hf))).mp
      rw [integral_sub hi (arc_int hf)]
      linarith only [h,he,hl]
    filter_upwards [hx,hy] with x h1 h2
    change f x ^ 2 - arcSquare (f x) = 0 at h2
    have hs := pow_le_pow_left₀ (arccos_nonneg _) (arccos_le_pi (cos (f x))) 2
    unfold arcSquare at h2
    exact ⟨by nlinarith only [h2,hs,sq_abs (f x),abs_nonneg (f x),pi_pos],h1⟩

theorem antipode {t : ℝ} (ht : miss m t = 0) : rotate (m*(t+π)) = -1 := by
  have hc : cos (m*(t+π)) = -1 := by unfold miss at ht; linarith only [ht]
  apply Complex.ext
  · rw [rotate_re,hc,Complex.neg_re,Complex.one_re]
  rw [rotate,Complex.exp_ofReal_mul_I_im,sin_neg,sin_eq_zero_iff_cos_eq.mpr (Or.inr hc),
    Complex.neg_im,Complex.one_im]

theorem periodic_center [NeZero m] (j : ℕ) :
    rotate (m*(center m j+π)) = -1 := by
  have h := grid_power (NeZero.pos m) 1 j
  rw [ray_pow,one_pow,Complex.ofReal_one,one_mul] at h
  exact h

theorem relative_root [NeZero m] {t : ℝ} (ht : miss m t = 0) (j : ℕ) :
    rotate (t-center m j) ^ m = 1 := by
  rw [rotate_nat]
  have h : rotate (m*(t-center m j)) * rotate (m*(center m j+π)) = -1 := by
    rw [← rotate_add,show (m:ℝ)*(t-center m j)+m*(center m j+π) = m*(t+π) by ring]
    exact antipode ht
  rwa [periodic_center,mul_neg_one,neg_inj] at h

theorem root_weight [NeZero m] {t : ℝ} {j : ℕ} (hj : j < m)
    (ha : |t| ≤ π) (hb : miss m t = 0) :
    (∑ k ∈ range m, rotate (t-center m j)^k) =
      if t = center m j then (m : ℂ) else 0 := by
  split_ifs with h
  · simp [h,rotate]
  have hg : rotate (t-center m j) ≠ 1 := by
    intro he
    have hc := congrArg Complex.re he
    rw [rotate_re,Complex.one_re] at hc
    have h0 := abs_lt.mp (center_mem hj)
    have h1 := abs_le.mp ha
    exact h (sub_eq_zero.mp ((cos_eq_one_iff_of_lt_of_lt
      (by linarith : -(2*π) < t-center m j) (by linarith)).mp hc))
  exact (mul_eq_zero.mp ((geom_sum_mul _ m).trans (sub_eq_zero.mpr (relative_root hb j))))
    |>.resolve_right (sub_ne_zero.mpr hg)

end ModularTime.Gowdy.HistoryReader.Grid

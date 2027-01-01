import HJRiccatiUnique

/-! # An exact boundary criterion for a single normalized mode

An arbitrary differentiable solution on a positive interval reaching
the origin is determined by its finite cubic limit. A solution with
such a limit exists on the whole positive real axis precisely when
the limit has nonzero imaginary part.
-/
noncomputable section
namespace ADM.Quantum.HJ.Riccati
open Filter Set
open scoped Topology Real
set_option maxHeartbeats 550000

variable {Y : ℝ → ℂ} {d : ℂ}

private theorem scaled_limit (h : Tendsto (cubic Y) (𝓝[>] (0:ℝ)) (𝓝 d)) (e : ℂ) :
    Tendsto (fun x : ℝ => residual Y e x / (x:ℂ)^3) (𝓝[>] (0:ℝ)) (𝓝 (d - e)) := by
  have t := (h.mul ((du e 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).sub
    ((dB e 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [u_zero, mul_one, show B e 0 = e by simp [B]] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < x from hx))
  change cubic Y x * u e x - B e x = residual Y e x / (x:ℂ)^3
  rw [cubic, residual, u]
  field_simp
  ring

theorem ratio_limit (h : Tendsto (cubic Y) (𝓝[>] (0:ℝ)) (𝓝 d)) :
    Tendsto (ratio Y d) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    ∀ᶠ x in 𝓝[>] (0:ℝ), residual Y (d+1) x ≠ 0 := by
  have hn : d - (d+1) ≠ 0 := by simp
  have ht := scaled_limit h (d+1)
  constructor
  · have t := (scaled_limit h d).div ht hn
    rw [sub_self, zero_div] at t
    refine t.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact div_div_div_cancel_right₀
      (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < x from hx)))) _ _
  · filter_upwards [ht.eventually_ne hn] with x hx
    intro e
    rw [e, zero_div] at hx
    exact hx rfl

theorem unique_boundary {s : Set ℝ} (hs : IsOpen s) (hc : IsPreconnected s)
    (h₀ : s ∈ 𝓝[>] (0:ℝ)) (hn : ∀ x ∈ s, x ≠ (0:ℝ)) (h : ∀ x ∈ s, SolvesAt Y x)
    (hd : Tendsto (cubic Y) (𝓝[>] (0:ℝ)) (𝓝 d)) :
    ∀ x ∈ s, u d x ≠ 0 ∧ Y x = y d x := by
  obtain ⟨ht,he⟩ := ratio_limit hd
  obtain ⟨r,hr,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (inter_mem h₀ he)
  change 0 < r at hr
  have deriv0 (x : ℝ) (hx : x ∈ Ioo 0 r) : HasDerivAt (ratio Y d) 0 x :=
    ratio_deriv hx.1.ne' (h x (sub hx).1) (sub hx).2
  obtain ⟨c,e⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (f := ratio Y d) (s := Ioo 0 r)
    (fun x hx => (deriv0 x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (deriv0 x hx).deriv)
  have ec : c = 0 := by
    have t : Tendsto (fun _ : ℝ => c) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      ht.congr' (eventually_of_mem (Ioo_mem_nhdsGT hr) e)
    exact tendsto_nhds_unique tendsto_const_nhds t
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr hr
  have ex : residual Y d x / residual Y (d+1) x = 0 := (e x hx).trans ec
  exact unique_interval hs hc hn h (sub hx).1 ((div_eq_zero_iff.mp ex).resolve_right (sub hx).2)

theorem unique_positive (h : ∀ z : ℝ, 0 < z → SolvesAt Y z)
    (hd : Tendsto (cubic Y) (𝓝[>] (0:ℝ)) (𝓝 d)) :
    ∀ z : ℝ, 0 < z → u d z ≠ 0 ∧ Y z = y d z :=
  unique_boundary isOpen_Ioi isPreconnected_Ioi self_mem_nhdsWithin
    (fun _ hx => ne_of_gt hx) h hd

theorem real_zero (hd : d.im = 0) :
    ∃ p ∈ Ioo 0 (π/2 + π), u d p = 0 := by
  let F (x : ℝ) := Real.cos x + x * Real.sin x + d.re * (Real.sin x - x * Real.cos x)
  have hc : Continuous F := (Real.continuous_cos.add (continuous_id.mul Real.continuous_sin)).add
    (continuous_const.mul (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)))
  have endpt : ∃ b : ℝ, 0 < b ∧ b ≤ π/2 + π ∧ F b < 0 := by
    rcases le_or_gt d.re 0 with hn | hp
    · refine ⟨π, Real.pi_pos, le_add_of_nonneg_left Real.pi_div_two_pos.le, ?_⟩
      simp only [F, Real.cos_pi, Real.sin_pi, mul_zero, add_zero, mul_neg, mul_one,
        zero_sub, neg_neg]
      exact add_neg_of_neg_of_nonpos neg_one_lt_zero
        (mul_nonpos_of_nonpos_of_nonneg hn Real.pi_pos.le)
    · refine ⟨π/2 + π, add_pos Real.pi_div_two_pos Real.pi_pos, le_rfl, ?_⟩
      simp only [F, Real.cos_add_pi, Real.sin_add_pi, Real.sin_pi_div_two,
        Real.cos_pi_div_two, neg_zero, mul_zero, sub_zero, zero_add, mul_neg, mul_one]
      exact add_neg (neg_lt_zero.mpr (add_pos Real.pi_div_two_pos Real.pi_pos)) (neg_lt_zero.mpr hp)
  obtain ⟨b,hb,hub,hfb⟩ := endpt
  have h0 : 0 < F 0 := by simp [F]
  obtain ⟨p,hp,hp0⟩ := intermediate_value_Ioo' hb.le hc.continuousOn
    (show (0:ℝ) ∈ Ioo (F b) (F 0) from ⟨hfb,h0⟩)
  have eq : (d.re:ℂ) = d := by
    simpa only [hd, Complex.ofReal_zero, zero_mul, add_zero] using Complex.re_add_im d
  refine ⟨p,⟨hp.1,hp.2.trans_le hub⟩,?_⟩
  rw [u_formula, ← eq]
  simpa only [F, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_zero] using congrArg Complex.ofReal hp0

/-- Existence at every positive real argument, among solutions having a
finite cubic limit. No assumption of analyticity is imposed on Y. -/
theorem positive_iff (d : ℂ) :
    (∃ Y : ℝ → ℂ, (∀ z : ℝ, 0 < z → SolvesAt Y z) ∧
      Tendsto (cubic Y) (𝓝[>] (0:ℝ)) (𝓝 d)) ↔ d.im ≠ 0 := by
  constructor
  · rintro ⟨Y,h,hd⟩ he
    obtain ⟨p,hp,hp0⟩ := real_zero he
    exact (unique_positive h hd p hp.1).1 hp0
  · intro hd
    exact ⟨y d, fun z _ => riccati d z (nonreal_ne d z hd),
      (cubic_limit d).mono_left (nhdsGT_le_nhdsNE 0)⟩

/-- The even boundary condition already fails on the finite interval
from zero to π. -/
theorem no_even_continuation :
    ¬ ∃ Y : ℝ → ℂ, (∀ z ∈ Ioo (0:ℝ) π, SolvesAt Y z) ∧
      Tendsto (cubic Y) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  rintro ⟨Y,h,hd⟩
  obtain ⟨p,hp,hp0⟩ := even_zero
  have e := unique_boundary isOpen_Ioo isPreconnected_Ioo (Ioo_mem_nhdsGT Real.pi_pos)
    (fun _ hx => hx.1.ne') h hd
  exact (e p ⟨Real.pi_div_two_pos.trans hp.1,hp.2⟩).1 hp0

/-- The original Hessian has the factor c/4. Its imaginary part is
positive exactly on one open half-plane of cubic data, for c ≠ 0. -/
theorem phase_imag_positive (c : ℝ) {z : ℝ} (hz : 0 < z) (hd : d.im ≠ 0) :
    (c / 4 * y d z : ℂ).im > 0 ↔ c * d.im > 0 := by
  have hn := Complex.normSq_pos.mpr (nonreal_ne d z hd)
  have e : (c / 4 * y d z : ℂ).im =
      (c * d.im) * (z^3 / (4 * Complex.normSq (u d z))) := by
    rw [show (c:ℂ)/4 = ((c/4:ℝ):ℂ) by simp, Complex.mul_im, Complex.ofReal_im,
      Complex.ofReal_re, zero_mul, add_zero, imag_y]
    field_simp
  rw [e]
  exact mul_pos_iff_of_pos_right (div_pos (pow_pos hz 3) (mul_pos (by norm_num) hn))

#print axioms phase_imag_positive
#print axioms ratio_limit
#print axioms unique_boundary
#print axioms unique_positive
#print axioms real_zero
#print axioms positive_iff
#print axioms no_even_continuation
end ADM.Quantum.HJ.Riccati

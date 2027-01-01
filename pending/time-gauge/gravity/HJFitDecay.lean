import HJFitReflection

/-! # The sharp ultraviolet threshold for equal-time width data

The two fitted families can both have leading ultraviolet limit p.
If the first has k times its reflected amplitude tending to zero,
the corresponding limit for the second measures the exact mismatch
between the magnitudes of the two expansion parameters.
-/
noncomputable section
namespace ADM.Quantum.HJ.Riccati
open Filter Set
open scoped Topology Real
set_option maxHeartbeats 620000

variable {c c' a : ℝ} {d p : ℂ}

private theorem norm_root (hp : p^2 = -1) : ‖p‖ = 1 := by
  rcases roots.mp hp with rfl | rfl <;> simp

private theorem reflect_bound (hp : p^2 = -1) (hn : d+p ≠ 0)
    (hr : reflect p d ≤ 1/2) : ‖d-p‖ ≤ 4 * reflect p d := by
  have h := norm_add_le (d-p) (p+p)
  rw [show d-p+(p+p)=d+p by ring] at h
  have h₂ := norm_add_le p p
  rw [norm_root hp] at h₂
  have hb : ‖d+p‖ ≤ ‖d-p‖+2 := by linarith
  have ht : 0 ≤ reflect p d := by unfold reflect; positivity
  have he : reflect p d * ‖d+p‖ = ‖d-p‖ := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hn)
  nlinarith [mul_le_mul_of_nonneg_left hb ht, mul_le_mul_of_nonneg_right hr (norm_nonneg (d-p))]

private theorem impedance_add_ne (hp : p^2 = -1) (hp' : 0 < c*p.im)
    (hd : 0 < c*d.im) (z : ℝ) : impedance d z + p ≠ 0 := by
  have e := impedance_norm (p := -p) (by rw [neg_sq, hp]) (right_ne_zero_of_mul hd.ne') z
  rw [sub_neg_eq_add, sub_neg_eq_add] at e
  intro he
  rw [he, norm_zero, zero_mul, eq_comm, norm_eq_zero] at e
  rw [eq_neg_of_add_eq_zero_left e, Complex.neg_im, mul_neg] at hd
  linarith

variable {ι : Type*} {l : Filter ι} {freq : ι → ℝ} {D D' : ι → ℂ}

/-- A fast reflection tail gives a vanishing complex error on the k scale,
uniformly with respect to the choice of real phase argument. -/
theorem impedance_fast (hp : p^2 = -1) (hp' : 0 < c*p.im)
    (hf : Tendsto freq l atTop) (hd : ∀ᶠ j in l, 0 < c*(D j).im)
    (hfast : Tendsto (fun j => freq j * reflect p (D j)) l (𝓝 0)) (z : ι → ℝ) :
    Tendsto (fun j => (freq j:ℂ) * (impedance (D j) (z j) - p)) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := hfast.const_mul 4
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [hd, hf.eventually (eventually_gt_atTop 1),
    hfast.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with j hj hk hr
  have hn : 0 < freq j := by linarith
  have ht : 0 ≤ reflect p (D j) := by unfold reflect; positivity
  have hb : reflect p (impedance (D j) (z j)) ≤ 1/2 := by
    rw [impedance_reflect hp (right_ne_zero_of_mul hj.ne')]
    exact le_trans (le_mul_of_one_le_left ht hk.le) (le_of_lt hr)
  have hd' := reflect_bound hp (impedance_add_ne hp hp' hj (z j)) hb
  rw [impedance_reflect hp (right_ne_zero_of_mul hj.ne')] at hd'
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn, mul_left_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_left hd' hn.le

/-- Any matching admissible family has a prescribed first correction
in the rotating coordinate, independent of the sample locations. -/
theorem fit_impedance_limit (hs : 0 < c*c') (ha : 0 < a)
    (hp : p^2 = -1) (hp' : 0 < c*p.im)
    (hf : Tendsto freq l atTop) (hd : ∀ᶠ j in l, 0 < c*(D j).im)
    (hfast : Tendsto (fun j => freq j * reflect p (D j)) l (𝓝 0))
    (he : ∀ᶠ j in l, modeWidth c' a (freq j) (D' j) = modeWidth c a (freq j) (D j)) :
    Tendsto (fun j => (freq j:ℂ) * (impedance (D' j) (modeArg c' a (freq j)) - p))
      l (𝓝 (gap c c' a : ℂ)) := by
  have h := (impedance_fast hp hp' hf hd hfast (fun j => modeArg c a (freq j))).add_const
    (gap c c' a : ℂ)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [hd, he, hf.eventually (eventually_gt_atTop 0)] with j hj e hk
  have hn := Complex.ofReal_ne_zero.mpr hk.ne'
  rw [impedance_gap hs ha hk hj e, Complex.ofReal_div]
  field_simp
  ring

private theorem recover_rate {w : ι → ℂ} {x : ℝ} (hp : p^2 = -1)
    (hf : Tendsto freq l atTop)
    (hw : Tendsto (fun j => (freq j:ℂ) * (w j - p)) l (𝓝 (x:ℂ))) :
    Tendsto (fun j => freq j * reflect p (w j)) l (𝓝 (|x| / 2)) := by
  have ht : Tendsto w l (𝓝 p) := by
    have h := (hw.mul (tendsto_inv_atTop_zero.comp hf).ofReal).add_const p
    rw [Complex.ofReal_zero, mul_zero, zero_add] at h
    refine h.congr' ?_
    filter_upwards [hf.eventually (eventually_gt_atTop 0)] with j hk
    have hn := Complex.ofReal_ne_zero.mpr hk.ne'
    rw [Function.comp_apply, Complex.ofReal_inv, mul_right_comm,
      mul_inv_cancel₀ hn, one_mul, sub_add_cancel]
  have hb := (ht.add_const p).norm
  have h₂ : ‖p+p‖ = 2 := by
    rw [← two_mul, norm_mul, norm_root hp, mul_one]
    norm_num
  rw [h₂] at hb
  have h := hw.norm.div hb (by norm_num)
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  refine h.congr' ?_
  filter_upwards [hf.eventually (eventually_gt_atTop 0)] with j hk
  rw [Pi.div_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, reflect, mul_div_assoc]

/-- The matching condition need only hold eventually and the reference
can be any admissible family with reflected amplitude o(1/k). -/
theorem fit_rate_general (hs : 0 < c*c') (ha : 0 < a)
    (hp : p^2 = -1) (hp' : 0 < c*p.im)
    (hf : Tendsto freq l atTop) (hd : ∀ᶠ j in l, 0 < c*(D j).im)
    (hfast : Tendsto (fun j => freq j * reflect p (D j)) l (𝓝 0))
    (he : ∀ᶠ j in l, modeWidth c' a (freq j) (D' j) = modeWidth c a (freq j) (D j)) :
    Tendsto (fun j => freq j * reflect p (D' j)) l (𝓝 (|gap c c' a| / 2)) := by
  have h := fit_impedance_limit hs ha hp hp' hf hd hfast he
  refine (recover_rate (w := fun j => impedance (D' j) (modeArg c' a (freq j))) hp hf h).congr' ?_
  filter_upwards [hd, he, hf.eventually (eventually_gt_atTop 0)] with j hj e hk
  have hK := (modeWidth_pos (left_ne_zero_of_mul hs.ne') ha hk _).mpr hj
  have hd' := (modeWidth_pos (right_ne_zero_of_mul hs.ne') ha hk (D' j)).mp (by rw [e]; exact hK)
  rw [impedance_reflect hp (right_ne_zero_of_mul hd'.ne')]

theorem gap_zero_iff (hs : 0 < c*c') (ha : 0 < a) : gap c c' a = 0 ↔ c = c' := by
  constructor
  · intro e
    have h : |c'| = |c| := sub_eq_zero.mp ((mul_eq_zero.mp
      ((div_eq_zero_iff.mp e).resolve_right (by norm_num : (4:ℝ) ≠ 0))).resolve_right ha.ne')
    rcases mul_pos_iff.mp hs with ⟨hc,hc'⟩ | ⟨hc,hc'⟩
    · rw [abs_of_pos hc, abs_of_pos hc'] at h
      exact h.symm
    · rw [abs_of_neg hc, abs_of_neg hc'] at h
      exact neg_injective h.symm
  · rintro rfl
    simp [gap]

/-- Two fast-decay families with matching high-frequency widths
determine the same expansion parameter at a known scale factor
and sign. -/
theorem fit_fast_iff [l.NeBot] (hs : 0 < c*c') (ha : 0 < a)
    (hp : p^2 = -1) (hp' : 0 < c*p.im)
    (hf : Tendsto freq l atTop) (hd : ∀ᶠ j in l, 0 < c*(D j).im)
    (hfast : Tendsto (fun j => freq j * reflect p (D j)) l (𝓝 0))
    (he : ∀ᶠ j in l, modeWidth c' a (freq j) (D' j) = modeWidth c a (freq j) (D j)) :
    Tendsto (fun j => freq j * reflect p (D' j)) l (𝓝 0) ↔ c = c' := by
  have h := fit_rate_general hs ha hp hp' hf hd hfast he
  constructor
  · intro h'
    have e := tendsto_nhds_unique h h'
    exact (gap_zero_iff hs ha).mp (abs_eq_zero.mp ((div_eq_zero_iff.mp e).resolve_right
      (by norm_num : (2:ℝ) ≠ 0)))
  · intro e
    rw [(gap_zero_iff hs ha).mpr e, abs_zero, zero_div] at h
    exact h

theorem fit_rate (hs : 0 < c*c') (ha : 0 < a) (hp : p^2 = -1) (hp' : 0 < c*p.im)
    (hf : Tendsto freq l atTop)
    (he : ∀ᶠ j in l, modeWidth c' a (freq j) (D' j) = modeWidth c a (freq j) p) :
    Tendsto (fun j => freq j * reflect p (D' j)) l (𝓝 (|gap c c' a| / 2)) := by
  apply fit_rate_general (D := fun _ => p) hs ha hp hp' hf (Eventually.of_forall fun _ => hp') _ he
  simp only [reflect, sub_self, norm_zero, zero_div, mul_zero]
  exact tendsto_const_nhds

#print axioms impedance_fast
#print axioms fit_impedance_limit
#print axioms fit_rate_general
#print axioms gap_zero_iff
#print axioms fit_fast_iff
#print axioms fit_rate
end ADM.Quantum.HJ.Riccati

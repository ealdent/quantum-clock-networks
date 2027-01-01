import GowdyVolumeUVLocal

/-! # Linear short-time control for each fixed number state

The integrated coefficient equation bounds each row uniformly over
all unit vectors. Applying the reverse evolution to the displacement
of a number state turns the row estimate into a norm estimate.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000

private theorem coeff_le (y : Oscillator) (j : ℕ) : ‖y j‖ ≤ ‖y‖ := by
  have he : ⟪ket j,y⟫_ℂ = y j := coordinate_apply j y
  rw [← he]
  exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans_eq (by rw [ket_norm,one_mul])

private theorem jacobi_le {w t W T : ℝ} (hw : |w| ≤ W) (ht : t ≤ T)
    (y : Oscillator) (j : ℕ) :
    ‖jacobi w t y j‖ ≤ ((j:ℝ) + 1/2 + j*W*Real.exp T) * ‖y‖ := by
  have hW : 0 ≤ W := (abs_nonneg _).trans hw
  have hs : ‖(j:ℂ) + 1‖ ≤ (j:ℝ)+1 := by
    exact (norm_add_le _ _).trans_eq (by rw [Complex.norm_natCast,norm_one])
  unfold jacobi
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  have he := Real.exp_le_exp.mpr ht
  have h2 : ‖(2:ℂ)‖ = 2 := by simp
  calc
    _ = (j:ℝ)/2 * ‖y (j-1)‖ + ‖(j:ℂ) + 1‖/2 * ‖y (j+1)‖ +
          j*|w| * Real.exp t * ‖y j‖ := by
      simp only [norm_mul,norm_div,Complex.norm_natCast,h2,Complex.norm_I,one_mul,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    _ ≤ (j:ℝ)/2 * ‖y‖ + ((j:ℝ)+1)/2 * ‖y‖ + j*W*Real.exp T * ‖y‖ := by
      gcongr <;> apply coeff_le
    _ = _ := by ring

/-- A row estimate on all test vectors, including those outside the strong domain. -/
theorem localOp_row_bound {w a b W T : ℝ} (hw : |w| ≤ W) (ha : a ≤ T) (hb : b ≤ T)
    (x : Oscillator) (j : ℕ) :
    ‖localOp w a b x j - x j‖ ≤ ((j:ℝ) + 1/2 + j*W*Real.exp T) * ‖x‖ * |b-a| := by
  rw [← localOp_integral]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
  have he := jacobi_le hw (ht.2.trans (max_le ha hb)) (localOp w a t x) j
  rwa [LinearIsometryEquiv.norm_map] at he

/-- The bound depends linearly on the occupation and the frequency bound. -/
theorem ket_bound {w a b W T : ℝ} (hw : |w| ≤ W) (ha : a ≤ T) (hb : b ≤ T)
    (j : ℕ) :
    ‖localOp w a b (ket j) - ket j‖ ≤ ((j:ℝ) + 1/2 + j*W*Real.exp T) * |b-a| := by
  let x := localOp w a b (ket j) - ket j
  change ‖x‖ ≤ _
  have hW : 0 ≤ W := (abs_nonneg _).trans hw
  by_cases hx : x = 0
  · rw [hx,norm_zero]
    positivity
  have hs : ⟪x,x⟫_ℂ = localOp w b a x j - x j := by
    change ⟪localOp w a b (ket j) - ket j,x⟫_ℂ = _
    rw [inner_sub_left,LinearIsometryEquiv.inner_map_eq_flip,localOp_symm]
    exact congrArg₂ (· - ·) (coordinate_apply j _) (coordinate_apply j _)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
  calc
    _ = ‖⟪x,x⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _),sq]
    _ ≤ ((j:ℝ) + 1/2 + j*W*Real.exp T) * ‖x‖ * |a-b| := by
      rw [hs]
      exact localOp_row_bound hw hb ha x j
    _ = _ := by rw [abs_sub_comm a b,mul_right_comm]

theorem ket_lipschitz (A W : ℝ) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w h : ℝ}, |w| ≤ W → |h| ≤ 1 →
      ‖localOp w A (A+h) (ket j) - ket j‖ ≤ C * |h| := by
  refine ⟨(j:ℝ) + 1/2 + j*|W| * Real.exp (A+1), by positivity, ?_⟩
  intro w h hw hh
  have ht : A + h ≤ A + 1 := add_le_add le_rfl (le_trans (le_abs_self _) hh)
  simpa only [add_sub_cancel_left] using
    ket_bound (hw.trans (le_abs_self W)) (by linarith : A ≤ A+1) ht j

#print axioms localOp_row_bound
#print axioms ket_bound
#print axioms ket_lipschitz

end ADM.Gowdy.VolumeUV

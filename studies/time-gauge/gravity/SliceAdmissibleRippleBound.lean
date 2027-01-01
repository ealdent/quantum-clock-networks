import SliceAdmissibleRippleJets

/-! # Uniform control of the whole first jet, independent of frequency -/
noncomputable section
namespace ADM.Slice.Endpoint.TwoSite.Ripple
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1000000

theorem wave_bound (x : X) (k : ℕ) (p : X) : ‖wave x k p‖ ≤ (2 * freq k)⁻¹ := by
  have hk := freq_pos k
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  rw [wave,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < (2 * freq k)⁻¹)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

theorem wave_d_bound (x : X) (k : ℕ) (p v : X) : ‖fderiv ℝ (wave x k) p v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  rw [wave_deriv,Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (norm_le_pi_norm v j)

theorem gate_bound (x : X) (k : ℕ) (p : X) :
    |gate x k p| ≤ 1 ∧ |1 - gate x k p| ≤ 1 := by
  have h := abs_le.mp (Real.abs_cos_le_one (freq k * (p 0 - x 0)))
  unfold gate
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem gate_d_bound (x : X) (k : ℕ) (p v : X) :
    |fderiv ℝ (gate x k) p v| ≤ 1/2 * (freq k * ‖v‖) := by
  have hk := freq_pos k
  rw [gate_deriv,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2),abs_mul,abs_neg,
    abs_mul,abs_of_pos hk]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm v 0) hk.le)

private theorem scaled (U : J) {a : ℝ} {w : X} {b : ℝ} (h : |a| * ‖w‖ ≤ b) :
    ‖a • U w‖ ≤ ‖U‖ * b := by
  rw [norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ |a| * (‖U‖ * ‖w‖) := mul_le_mul_of_nonneg_left (U.le_opNorm w) (abs_nonneg _)
    _ = ‖U‖ * (|a| * ‖w‖) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h (norm_nonneg _)

theorem ripple_bound (x : X) (k : ℕ) (U W : J) (p : X) :
    ‖ripple x k U W p‖ ≤ (‖U‖ + ‖W‖) * (2 * freq k)⁻¹ := by
  obtain ⟨hu,hw⟩ := gate_bound x k p
  rw [ripple,add_mul]
  apply (norm_add_le _ _).trans
  exact add_le_add
    (scaled U ((mul_le_of_le_one_left (norm_nonneg _) hu).trans (wave_bound x k p)))
    (scaled W ((mul_le_of_le_one_left (norm_nonneg _) hw).trans (wave_bound x k p)))

/-- The derivative of the mask grows as N, canceled by the wave height 1/(2N). -/
theorem ripple_d_bound (x : X) (k : ℕ) (U W : J) (p : X) :
    ‖fderiv ℝ (ripple x k U W) p‖ ≤ 5/4 * (‖U‖ + ‖W‖) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hk := freq_pos k
  have hd : |fderiv ℝ (gate x k) p v| * ‖wave x k p‖ ≤ ‖v‖/4 := calc
    _ ≤ 1/2 * (freq k * ‖v‖) * (2 * freq k)⁻¹ :=
      mul_le_mul (gate_d_bound x k p v) (wave_bound x k p) (norm_nonneg _) (by positivity)
    _ = _ := by field_simp; ring
  have hc {a : ℝ} (ha : |a| ≤ 1) : |a| * ‖fderiv ℝ (wave x k) p v‖ ≤ ‖v‖ :=
    (mul_le_of_le_one_left (norm_nonneg _) ha).trans (wave_d_bound x k p v)
  obtain ⟨hu,hw⟩ := gate_bound x k p
  have hn : |-(fderiv ℝ (gate x k) p v)| * ‖wave x k p‖ ≤ ‖v‖/4 := by rwa [abs_neg]
  rw [ripple_deriv]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (scaled U (hc hu)) (scaled U hd)))
    ((norm_add_le _ _).trans (add_le_add (scaled W (hc hw)) (scaled W hn)))).trans
    (le_of_eq (by ring)))

theorem jet_bound (x : X) (k : ℕ) (U W : J) (p : X) :
    ‖jet (ripple x k U W) p‖ ≤ 2 * (‖U‖ + ‖W‖) := by
  rw [jet,Prod.norm_def]
  apply max_le
  · have hk : 1 ≤ 2 * freq k := by linarith [freq_one k]
    have hu : (2 * freq k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk
    exact (ripple_bound x k U W p).trans
      ((mul_le_of_le_one_right (by positivity) hu).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num)))
  · exact (ripple_d_bound x k U W p).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

#print axioms ripple_bound
#print axioms ripple_d_bound
#print axioms jet_bound
end ADM.Slice.Endpoint.TwoSite.Ripple

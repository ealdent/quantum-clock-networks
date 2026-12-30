import GowdyBeamNoise

/-! # A projected coherent state is an approximate eigenvector of the full integrated operator -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


variable {A : ℝ}

def vector (n : ℕ) (r : ℝ) : test := ⟨prepared n r,prepared_test n r⟩

theorem normalized_packet (n : ℕ) (r : ℝ) :
    (weight n r:ℂ) • vector n r = packet (data n r) := Subtype.ext (prepared_eq n r)

theorem projected_expansion (B : Prescription) (n : ℕ) (r : ℝ) :
    (weight n r:ℂ) • (B.evaluate (vector n r) -
      (signalPart B n r:ℂ) • prepared n r) = avgMap (remainder B n r) := by
  rw [smul_sub,← map_smul,normalized_packet,B.evaluate_packet,expansion,
    map_add,map_smul,smul_comm (weight n r:ℂ),prepared_eq]
  change (signalPart B n r:ℂ) • projection n r + _ - _ = _
  abel

def initial (A h : ℝ) := prepared (idx h) (extent A h)

def action (B : Prescription) (A h : ℝ) :=
  period⁻¹ • B.evaluate (vector (idx h) (extent A h))

def ideal (B : Prescription) (A h : ℝ) :=
  h * signalPart B (idx h) (extent A h) / circumference

theorem action_graph (B : Prescription) (A h : ℝ) :
    (initial A h,action B A h) ∈ B.metricMean.graph := by
  rw [B.metric_graph]
  dsimp only [action]
  rw [smul_inv_smul₀ period_ne]
  exact B.evaluate_graph (vector (idx h) (extent A h))

theorem scaled_R {h : ℝ} (hh : 0 < h) : h*(R h)^2 = 1 := by
  rw [R,div_pow,Real.sq_sqrt hh.le]
  field_simp

theorem small_error (ha : 0 < A) {B : ℝ → Prescription}
    (hb : ∃ D : ℝ, ∀ h n r, 1 ≤ r → ‖remainder (B h) n r‖ ≤ D*r*Defect.K n) :
    Tendsto (fun h : ℝ => (h:ℂ) • ((B h).evaluate (vector (idx h) (extent A h)) -
      (signalPart (B h) (idx h) (extent A h):ℂ) • initial A h)) small (𝓝 0) := by
  obtain ⟨D,hD⟩ := hb
  have he : Tendsto (extent A) small atTop := R_limit.const_mul_atTop (gain_pos ha)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply tends ha (Eventually.of_forall (fun _ => norm_nonneg _)) (‖avgMap‖ * |D| * gain A)
  filter_upwards [h_pos,he.eventually (eventually_ge_atTop 1)] with h hh hr
  have hw : 0 ≤ mass A h := norm_nonneg _
  have hk := wave_gt h
  have hR := R_pos hh
  have hE : 0 < extent A h := by linarith
  have hg := gain_pos ha
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,mul_left_comm,
    ← abs_of_nonneg hw,← Real.norm_eq_abs,← Complex.norm_real,← norm_smul]
  unfold mass initial
  rw [projected_expansion]
  calc
    _ ≤ h*(‖avgMap‖ * ‖remainder (B h) (idx h) (extent A h)‖) :=
      mul_le_mul_of_nonneg_left (avgMap.le_opNorm _) hh.le
    _ ≤ h*(‖avgMap‖*(D*extent A h*wave h)) := by
      gcongr
      exact hD _ _ _ hr
    _ ≤ h*(‖avgMap‖*(|D| * extent A h*wave h^2)) := by
      apply mul_le_mul_of_nonneg_left _ hh.le
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg avgMap)
      exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self D) hE.le)
        (by nlinarith) (by linarith) (by positivity)
    _ = _ := by
      rw [extent]
      apply (mul_right_cancel₀ hR.ne')
      rw [mul_assoc (wave h^2 / R h),mul_comm (‖avgMap‖ * |D| * gain A) _,← mul_assoc (wave h^2/R h),div_mul_cancel₀ _ hR.ne']
      linear_combination ‖avgMap‖ * |D| * gain A * wave h^2 * scaled_R hh

theorem family_residual (ha : 0 < A) {B : ℝ → Prescription}
    (hb : ∃ D : ℝ, ∀ h n r, 1 ≤ r → ‖remainder (B h) n r‖ ≤ D*r*Defect.K n) :
    Tendsto (fun h : ℝ => (h:ℂ) • action (B h) A h -
      (ideal (B h) A h : ℂ) • initial A h) small (𝓝 0) := by
  have h0 := (small_error ha hb).const_smul (period⁻¹)
  rw [smul_zero] at h0
  refine h0.congr' (Eventually.of_forall fun h => ?_)
  dsimp only [action,ideal]
  rw [smul_comm (period⁻¹),smul_sub,smul_sub,Complex.ofReal_div,Complex.ofReal_mul]
  rw [show period = (circumference:ℂ) by rfl]
  module

theorem residual (ha : 0 < A) {B : Prescription} (hb : Controlled B) :
    Tendsto (fun h : ℝ => (h:ℂ) • action B A h -
      (ideal B A h : ℂ) • initial A h) small (𝓝 0) := by
  obtain ⟨D,hD⟩ := remainder_bound hb
  exact family_residual (B:=fun _ => B) ha ⟨D,fun _ => hD⟩

#print axioms projected_expansion
#print axioms action_graph
#print axioms residual

end ADM.Gowdy.Beam

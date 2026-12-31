import SliceTimeTileBracket
import SliceTimeTileSlab

/-! # A continuous pair of time-dependent maps, uniform in the width of the interval -/
noncomputable section
namespace ADM.Slice.TimeTile
open Filter Set MeasureTheory Pair
open scoped Topology Real InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1300000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {G V : ℝ → Op E} {a R r t : ℝ}

theorem left_modulus (_g : Regular G V) (hR : 0 < R) (a r t : ℝ) :
    ‖left G V a R t - left G V a R r‖^2 ≤ (1/2)*|t-r| := by
  have hb : ∀ᵐ _z ∂square, ‖Real.sqrt R • (1 : Op E)‖ ≤ Real.sqrt R := by
    refine Eventually.of_forall fun _ => ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg R) ContinuousLinearMap.norm_id_le
  refine (strip_modulus (a:=a) (L:=left G V a R)
    (f:=fun _ => Real.sqrt R • (1 : Op E)) strip_fst hb hR
    (fun t => (left_rep G V a R t).1) r t).trans_eq ?_
  rw [Real.sq_sqrt hR.le]
  field_simp

theorem right_modulus (g : Regular G V) {M : ℝ} (h : Bounds G V a R M)
    (hR : 0 < R) (r t : ℝ) :
    ‖right G V a R t - right G V a R r‖^2 ≤ 8 * M^4 * |t-r| := by
  have hb : ∀ᵐ z ∂square, ‖(2*Real.sqrt R)⁻¹ • kernel G V a R z‖ ≤
      4 * M^2 * Real.sqrt R := by
    refine (h.kernel_bound hR).mono fun z hz => ?_
    have hp : 0 < 2 * Real.sqrt R := by positivity
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp]
    refine hz.trans_eq ?_
    calc
      _ = 8 * (Real.sqrt R)^2 * M^2 := by rw [Real.sq_sqrt hR.le]
      _ = _ := by ring
  refine (strip_modulus (a:=a) (L:=right G V a R)
    (f:=fun z => (2*Real.sqrt R)⁻¹ • kernel G V a R z) strip_snd hb hR
    (right_rep g hR a) r t).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt hR.le]
  field_simp
  ring

/-- No inverse radius enters the modulus of continuity. This bound holds for
all real arguments of the maps, including the part outside the calibration interval. -/
theorem modulus (g : Regular G V) :
    ∃ D : ℝ, 0 < D ∧ ∀ a R r t : ℝ, |a| ≤ 5 → 0 < R → R ≤ 1 →
      ‖left G V a R t - left G V a R r‖^2 ≤ D * |t-r| ∧
      ‖right G V a R t - right G V a R r‖^2 ≤ D * |t-r| := by
  obtain ⟨M,_,hM⟩ := bounds_over g (-10) 10
  refine ⟨1 + 8*M^4,by positivity,?_⟩
  intro a R r t ha hR hu
  obtain ⟨hl,hb⟩ := abs_le.mp ha
  have h := hM a R (by linarith) hR (by linarith)
  constructor
  · exact (left_modulus g hR a r t).trans
      (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (M^2)]) (abs_nonneg _))
  · exact (right_modulus g h hR r t).trans
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

private theorem continuous_of_modulus {F : Type*} [NormedAddCommGroup F]
    {L : ℝ → F} {C : ℝ}
    (hc : 0 ≤ C) (h : ∀ r t : ℝ, ‖L t - L r‖^2 ≤ C*|t-r|) :
    Continuous L := by
  rw [continuous_iff_continuousAt]
  intro r
  change Tendsto L (𝓝 r) (𝓝 (L r))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht : Tendsto (fun t => Real.sqrt (C*|t-r|)) (𝓝 r) (𝓝 0) := by
    simpa only [sub_self,abs_zero,mul_zero,Real.sqrt_zero] using
      (show Continuous (fun t : ℝ => Real.sqrt (C*|t-r|)) by fun_prop).tendsto r
  exact squeeze_zero (fun t => norm_nonneg (L t - L r))
    (fun t => (Real.le_sqrt (norm_nonneg (L t - L r)) (by positivity)).mpr (h r t)) ht

theorem left_continuous (g : Regular G V) (hR : 0 < R) (a : ℝ) :
    Continuous (left G V a R) :=
  continuous_of_modulus (L:=left G V a R) (by norm_num : (0:ℝ) ≤ 1/2) (left_modulus g hR a)

theorem right_continuous (g : Regular G V) (hR : 0 < R) (a : ℝ) :
    Continuous (right G V a R) := by
  obtain ⟨M,h⟩ := bounds_at g a hR
  exact continuous_of_modulus (L:=right G V a R) (by positivity : 0 ≤ 8*M^4) (right_modulus g h hR)

#print axioms modulus
#print axioms left_continuous
#print axioms right_continuous
end ADM.Slice.TimeTile

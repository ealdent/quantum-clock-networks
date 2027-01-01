import ShearWeakPOVM
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Real directional derivatives along arbitrary state curves -/
noncomputable section
namespace ADM.Quantum.Shear.Weak
open MeasureTheory Filter
open scoped Topology InnerProductSpace
attribute [local instance] VolumeLaw.cylinders
set_option maxHeartbeats 1230000
set_option synthInstance.maxHeartbeats 250000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (M : POVM H) (x y : H)
  {f : Q → ℝ} (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ 1)

include hb in
theorem mean_bound : ‖mean M x f‖ ≤ ‖x‖^2 := by
  refine (norm_integral_le_of_norm_le_const (μ:=born M x) (Eventually.of_forall hb)).trans_eq ?_
  rw [one_mul,measureReal_def,born_mass,ENNReal.toReal_ofReal (sq_nonneg _)]

include hf hb

theorem variation_abs :
    ‖variation M x y f‖ ≤ 2 * ‖y‖ * Real.sqrt (mean M x (fun z => (f z)^2)) := by
  have hn : 0 ≤ mean M x (fun z => (f z)^2) := integral_nonneg fun _ => sq_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Real.norm_eq_abs,sq_abs,mul_pow,mul_pow,Real.sq_sqrt hn,
    show (2:ℝ)^2 = 4 by norm_num]
  exact variation_bound M x y hf hb

theorem mean_distance :
    ‖mean M y f - mean M x f‖ ≤
      2*‖y-x‖*Real.sqrt (mean M x (fun z => (f z)^2)) + ‖y-x‖^2 := by
  have e : mean M y f - mean M x f = variation M x (y-x) f + mean M (y-x) f := by
    rw [variation,add_sub_cancel,sub_add_cancel]
  rw [e]
  exact (norm_add_le _ _).trans
    (add_le_add (variation_abs M x (y-x) hf hb) (mean_bound M (y-x) hb))

theorem continuous_mean : Continuous fun v => mean M v f := by
  refine continuous_iff_continuousAt.mpr fun v => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h : Tendsto (fun u => ‖u-v‖) (𝓝 v) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id
  refine squeeze_zero (fun _ => norm_nonneg _) (fun u => mean_distance M v u hf hb) ?_
  simpa only [mul_zero,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] using
    (((h.const_mul 2).mul_const (Real.sqrt (mean M v (fun z => (f z)^2)))).add (h.pow 2))

theorem continuous_variation : Continuous fun v => variation M x v f := by
  have hh := continuous_mean M hf hb
  exact ((hh.comp (continuous_const.add continuous_id)).sub continuous_const).sub hh

variable [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]

theorem curve_derivative {c : ℝ → H} {d : H} (hc : HasDerivAt c d 0) :
    HasDerivAt (fun s => mean M (c s) f) (variation M (c 0) d f) 0 := by
  let u (s : ℝ) := s⁻¹ • (c s - c 0)
  have hu : Tendsto u (𝓝[≠] (0:ℝ)) (𝓝 d) := by
    simpa only [zero_add] using hasDerivAt_iff_tendsto_slope_zero.mp hc
  have hv := ((continuous_variation M (c 0) hf hb).tendsto d).comp hu
  have hm := ((continuous_mean M hf hb).tendsto d).comp hu
  have hl : Tendsto (fun s => variation M (c 0) (u s) f + s * mean M (u s) f)
      (𝓝[≠] (0:ℝ)) (𝓝 (variation M (c 0) d f)) := by
    simpa only [Function.comp_apply,zero_mul,add_zero] using
      hv.add ((show Tendsto (fun s : ℝ => s) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds).mul hm)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hn : s ≠ 0 := hs
  have e := mean_expand M (c 0) (u s) hf hb s
  have eq : c 0 + (s:ℂ) • u s = c s := by
    dsimp only [u]
    rw [show (s:ℂ) = s • (1:ℂ) by rw [Complex.real_smul,mul_one],smul_assoc,
      one_smul,smul_inv_smul₀ hn,add_sub_cancel]
  rw [eq] at e
  rw [zero_add,e,smul_eq_mul]
  field_simp
  ring

#print axioms variation_abs
#print axioms continuous_mean
#print axioms curve_derivative
end ADM.Quantum.Shear.Weak

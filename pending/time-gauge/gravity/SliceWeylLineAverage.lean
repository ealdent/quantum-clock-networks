import SliceWeylLineBase

/-! # Single-frequency time averages and their detuning bound -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Line
open Filter MeasureTheory WaveSharp
open Quantum.AntiWick.Infinite (neutral)
open scoped Real Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000

theorem oscillation {a : ℝ} (ha : a ≠ 0) (z : ℂ) (T : ℝ) :
    (∫ t in (0:ℝ)..T, phase (a*t) * z) =
      (phase (a*T)-1) * (z/((a:ℂ)*Complex.I)) := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => phase (a*t))
      (phase (a*t) * (a*Complex.I)) t := by
    simpa only [mul_one] using
      (((hasDerivAt_id' t).const_mul a).ofReal_comp.mul_const Complex.I).cexp
  have h' (t : ℝ) : HasDerivAt (fun t : ℝ => phase (a*t)*(z/((a:ℂ)*Complex.I)))
      (phase (a*t)*z) t := by
    have he : (a:ℂ)*Complex.I ≠ 0 :=
      mul_ne_zero (by exact_mod_cast ha) Complex.I_ne_zero
    simpa only [mul_assoc,mul_div_cancel₀ _ he] using (hd t).mul_const (z/((a:ℂ)*Complex.I))
  have hc : Continuous (fun t : ℝ => phase (a*t) * z) := by unfold phase; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h' t)
      (hc.intervalIntegrable _ _),mul_zero,Particles.phase_zero,sub_mul]

theorem oscillation_limit {a : ℝ} (ha : a ≠ 0) (z : ℂ) :
    Tendsto (fun T : ℝ => (T:ℂ)⁻¹ * ∫ t in (0:ℝ)..T, phase (a*t)*z) atTop (𝓝 0) := by
  have ht : Tendsto (fun T : ℝ => (2 * ‖z / ((a:ℂ)*Complex.I)‖) / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  rw [oscillation ha,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT,
    norm_mul,div_eq_mul_inv _ T,mul_comm _ T⁻¹]
  have h : ‖phase (a*T) - 1‖ ≤ 2 := by
    simpa only [phase_norm,norm_one,one_add_one_eq_two] using norm_sub_le (phase (a*T)) 1
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (by positivity)

theorem eigen_formula {x y : Space} {a b : ℝ}
    (hx : ∀ t : ℝ, flow t x = phase (-(a*t)) • x)
    (hy : ∀ t : ℝ, flow t y = phase (-(b*t)) • y)
    (freq : ℝ) (A : Pair.Op Space) (T : ℝ) :
    coefficient freq A x y T =
      (T:ℂ)⁻¹ * ∫ t in (0:ℝ)..T, phase ((freq+a-b)*t)*⟪x,A y⟫_ℂ := by
  unfold coefficient
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [hx,hy,map_smul,inner_smul_left,inner_smul_right,← phase_neg,neg_neg,
    show (freq+a-b)*t = freq*t+(a*t+-(b*t)) by ring,
    phase_add _ (a*t+-(b*t)),phase_add (a*t) (-(b*t))]
  ring

#print axioms oscillation_limit
#print axioms eigen_formula
end ADM.Slice.Tidal.Fock.Line

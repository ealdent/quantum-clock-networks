import SliceWeylEscape
import SliceWeylLineCost

/-! # Detuning a fixed complex amplitude on any nonempty time interval -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Thermal
open MeasureTheory Filter Set
open WaveSharp (phase phase_norm phase_add phase_neg)
open Escape (tone energyMass mass_sum mass_nonneg)
open scoped Topology Real ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000

/-- Integrated squared error for a component of energy `a`, target energy `E`. -/
def componentCost (l r : ℝ) (c : ℂ) (E a : ℝ) : ℝ :=
  ∫ t in l..r, ‖tone a t - c * tone E t‖ ^ 2

private theorem component_expand (a E : ℝ) (c : ℂ) (t : ℝ) :
    ‖tone a t - c * tone E t‖ ^ 2 =
      1 + ‖c‖^2 - 2 * (phase ((E-a)*t) * conj c).re := by
  rw [tone,tone,Complex.sq_norm,Complex.normSq_sub,← Complex.sq_norm,← Complex.sq_norm,
    phase_norm,norm_mul,phase_norm,mul_one,one_pow,map_mul,← phase_neg,
    mul_comm (conj c),← mul_assoc,← phase_add,show -(a*t) + - -(E*t) = (E-a)*t by ring]

private theorem oscillation_bound {u : ℝ} (hu : u ≠ 0) (z : ℂ) (l r : ℝ) :
    ‖∫ t in l..r, phase (u*t) * z‖ ≤ 2 * ‖z‖ / |u| := by
  have hc : Continuous (fun t : ℝ => phase (u*t)*z) := by unfold phase; fun_prop
  rw [← intervalIntegral.integral_interval_sub_left
    (hc.intervalIntegrable 0 r) (hc.intervalIntegrable 0 l),Line.oscillation hu,
    Line.oscillation hu,← sub_mul,sub_sub_sub_cancel_right,
    norm_mul,norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    mul_div_assoc 2 ‖z‖]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (norm_sub_le _ _).trans ?_
  norm_num [phase_norm]

theorem component_nonneg {l r : ℝ} (hl : l ≤ r) (c : ℂ) (E a : ℝ) :
    0 ≤ componentCost l r c E a :=
  intervalIntegral.integral_nonneg hl fun _ _ => sq_nonneg _

theorem component_lower {l r : ℝ} (hl : l ≤ r) (c : ℂ) {E a : ℝ} (ha : E ≠ a) :
    (r-l) * (1 + ‖c‖^2) - 4 * ‖c‖ / |E-a| ≤ componentCost l r c E a := by
  let f (t : ℝ) := phase ((E-a)*t) * conj c
  have hc : Continuous f := by unfold f phase; fun_prop
  have hu : (∫ t in l..r, (f t).re) = (∫ t in l..r, f t).re := by
    rw [intervalIntegral.integral_of_le hl,intervalIntegral.integral_of_le hl]
    exact integral_re (hc.intervalIntegrable l r).1
  have hm : (∫ t in l..r, f t).re ≤ 2 * ‖c‖ / |E-a| := by
    refine (Complex.re_le_norm _).trans ?_
    simpa only [norm_star,starRingEnd_apply] using
      oscillation_bound (sub_ne_zero.mpr ha) (conj c) l r
  unfold componentCost
  simp only [component_expand]
  have hc' : Continuous (fun t : ℝ => 2 * (f t).re) :=
    continuous_const.mul (Complex.continuous_re.comp hc)
  change _ ≤ ∫ t in l..r, (1 + ‖c‖^2) - 2 * (f t).re
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    (hc'.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,hu]
  apply sub_le_sub_left
  exact (mul_le_mul_of_nonneg_left hm zero_le_two).trans (le_of_eq (by ring))

#print axioms component_lower
end ADM.Slice.Tidal.Fock.Thermal

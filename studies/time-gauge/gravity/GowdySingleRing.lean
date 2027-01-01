import GowdyBeamLocal
import GowdySingleFinite

/-! # Independent physical standing-wave rings, one per active harmonic -/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Real (cos sin exp)
open Beam (circumference circumference_pos)

/-- Momentum launch of radius r on the first real oscillator. -/
def axis (r : ℝ) : Label := ⟨0,r,0,0⟩

def orbit (r θ : ℝ) : H₂ := R θ (coherent (axis r))

theorem orbit_cont (r : ℝ) : Continuous (orbit r) := R_continuous _

theorem orbit_periodic (r : ℝ) : Function.Periodic (orbit r) circumference :=
  fun θ => R_period θ _

def radial (r : ℝ) : H₂ := ∫ θ in (0:ℝ)..circumference, orbit r θ

theorem radial_fixed (r θ : ℝ) : R θ (radial r) = radial r := by
  let L := (R θ).toContinuousLinearEquiv.toContinuousLinearMap
  change L (∫ t in (0:ℝ)..circumference, orbit r t) = _
  rw [← L.intervalIntegral_comp_comm ((orbit_cont r).intervalIntegrable _ _)]
  change (∫ t in (0:ℝ)..circumference, R θ (R t (coherent (axis r)))) = _
  simp only [←R_add]
  exact shifted_integral (orbit_cont r) (orbit_periodic r) θ

theorem orbit_inner (r θ : ℝ) :
    ⟪coherent (axis r),orbit r θ⟫_ℂ = (exp (-r^2 * Beam.gap θ / 2):ℂ) := by
  have h : Label.distanceSq (axis r) (Label.rot θ (axis r)) = 2*r^2 * Beam.gap θ := by
    simp only [axis,Label.distanceSq,Label.rot,Beam.gap]
    linear_combination r^2 * Real.sin_sq_add_cos_sq θ
  rw [orbit,R_coherent,coherent_gram,h,
    show Label.symp (axis r) (Label.rot θ (axis r)) = 0 by
      simp [axis,Label.symp,Label.rot],neg_zero,zero_div,phase_zero,one_mul]
  congr 2
  ring

theorem radial_sq (r : ℝ) :
    ‖radial r‖^2 = circumference * ∫ θ in (0:ℝ)..circumference, exp (-r^2 * Beam.gap θ / 2) := by
  have he : ⟪coherent (axis r),radial r⟫_ℂ =
      ((∫ θ in (0:ℝ)..circumference, exp (-r^2 * Beam.gap θ / 2):ℝ):ℂ) := by
    let L := innerSL ℂ (coherent (axis r))
    change L (∫ θ in (0:ℝ)..circumference, orbit r θ) = _
    rw [← L.intervalIntegral_comp_comm ((orbit_cont r).intervalIntegrable _ _),
      ← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr (fun θ _ => orbit_inner r θ)
  have hc (θ : ℝ) : ⟪radial r,orbit r θ⟫_ℂ = ⟪radial r,coherent (axis r)⟫_ℂ := by
    have h := (R θ).inner_map_map (radial r) (coherent (axis r))
    rw [radial_fixed] at h
    exact h
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  let L := innerSL ℂ (radial r)
  change (L (∫ θ in (0:ℝ)..circumference, orbit r θ)).re = _
  rw [← L.intervalIntegral_comp_comm ((orbit_cont r).intervalIntegrable _ _)]
  change (∫ θ in (0:ℝ)..circumference, ⟪radial r,orbit r θ⟫_ℂ).re = _
  simp only [hc,intervalIntegral.integral_const,sub_zero,Complex.real_smul]
  rw [←inner_conj_symm,he]
  simp

def floorConst := circumference * exp (-1)

theorem floorConst_pos : 0 < floorConst := mul_pos circumference_pos (Real.exp_pos _)

theorem radial_floor {r : ℝ} (hr : 1 ≤ r) : floorConst / r ≤ ‖radial r‖^2 := by
  have hp := zero_lt_one.trans_le hr
  have hq : 1/r ≤ circumference := by
    have hs := Real.abs_sin_le_abs (x:=Real.pi/2)
    rw [Real.sin_pi_div_two,abs_one,abs_of_pos (by positivity)] at hs
    unfold circumference
    linarith [one_div_le_one_div_of_le zero_lt_one hr]
  have hf : Continuous (fun θ => exp (-r^2 * Beam.gap θ / 2)) := by unfold Beam.gap; fun_prop
  rw [floorConst,mul_div_assoc,radial_sq]
  apply mul_le_mul_of_nonneg_left _ circumference_pos.le
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 (1/r))
    (hf.intervalIntegrable _ circumference)]
  refine le_add_of_le_of_nonneg ?_
    (intervalIntegral.integral_nonneg hq fun _ _ => (Real.exp_pos _).le)
  rw [show exp (-1) / r = ∫ _ in (0:ℝ)..(1/r), exp (-1) by
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]; ring]
  apply intervalIntegral.integral_mono_on (by positivity) (continuous_const.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)
  intro θ hθ
  have ht : θ * r ≤ 1 := (le_div_iff₀ hp).mp hθ.2
  have hs : (θ*r)^2 ≤ 1^2 := pow_le_pow_left₀ (mul_nonneg hθ.1 hp.le) ht 2
  exact Real.exp_le_exp.mpr (by
    nlinarith only [hs,mul_le_mul_of_nonneg_left (Beam.gap_bound θ) (sq_nonneg r)])

theorem radial_pos {r : ℝ} (hr : 1 ≤ r) : 0 < ‖radial r‖ := by
  have hp := (div_pos floorConst_pos (zero_lt_one.trans_le hr)).trans_le (radial_floor hr)
  nlinarith only [hp,norm_nonneg (radial r)]

def ringState (r : ℝ) : H₂ := (‖radial r‖⁻¹:ℝ) • radial r

theorem ring_unit {r : ℝ} (hr : 1 ≤ r) : ‖ringState r‖ = 1 := by
  rw [ringState,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (radial_pos hr).ne']

theorem ring_fixed (r θ : ℝ) : R θ (ringState r) = ringState r := by
  rw [ringState,← Complex.coe_smul,map_smul,radial_fixed]

#print axioms ring_fixed
#print axioms radial_floor
#print axioms ring_unit

end ADM.Gowdy.Single

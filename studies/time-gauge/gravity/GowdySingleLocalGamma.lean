import GowdySingleDomain
import GowdyBeamAction

/-! # Accumulated mean-geometry action at a single ring -/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Renorm
open Beam (circumference circumference_pos)

def spinMean (v : H₂) : H₂ := ∫ θ in (0:ℝ)..circumference, R θ v

theorem spin_sub (v w : H₂) :
    spinMean (v-w) = spinMean v - spinMean w := by
  simp only [spinMean,map_sub]
  exact intervalIntegral.integral_sub ((R_continuous v).intervalIntegrable _ _)
    ((R_continuous w).intervalIntegrable _ _)

theorem spin_smul (a : ℂ) (v : H₂) : spinMean (a • v) = a • spinMean v := by
  simp only [spinMean,map_smul,intervalIntegral.integral_smul]

theorem spin_norm (x : H₂) : ‖spinMean x‖ ≤ ‖x‖ * circumference := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=circumference) (f:=fun θ => R θ x) (C:=‖x‖)
    (fun θ _ => (R θ).norm_map x |>.le)
  rw [sub_zero,abs_of_pos circumference_pos] at h
  exact h

def ringEnergy (F : Form) (c r : ℝ) :=
  (‖radial r‖⁻¹:ℝ) • spinMean (siteEnergy F c (axis r))

theorem ring_dual (F : Form) (c r : ℝ) (z : Label) :
    ⟪coherent z,ringEnergy F c r⟫_ℂ = ⟪siteEnergy F c z,ringState r⟫_ℂ := by
  rw [ringEnergy,ringState,←Complex.coe_smul,←Complex.coe_smul,
    inner_smul_right,inner_smul_right]
  congr 1
  let v := siteEnergy F c (axis r)
  let L := innerSL ℂ (coherent z)
  let M := innerSL ℂ (siteEnergy F c z)
  change L (∫ θ in (0:ℝ)..circumference, R θ v) = M (∫ θ in (0:ℝ)..circumference, orbit r θ)
  rw [←L.intervalIntegral_comp_comm ((R_continuous v).intervalIntegrable _ _),
    ←M.intervalIntegral_comp_comm ((orbit_cont r).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr (fun θ _ => ?_)
  change ⟪coherent z,R θ (siteEnergy F c (axis r))⟫_ℂ = ⟪siteEnergy F c z,orbit r θ⟫_ℂ
  rw [orbit,siteEnergy_rot,R_coherent,siteEnergy_symmetric]

theorem fluct_axis (F : Form) (r : ℝ) :
    Beam.fluctuation F (axis r) = (r:ℂ) • Beam.fluctuation F (axis 1) := by
  simp only [Beam.fluctuation,Beam.linear,fstZ,sndZ,label,axis,Complex.ofReal_zero,
    Complex.ofReal_one,zero_mul,mul_zero,zero_add,add_zero,one_mul,map_mul,
    Complex.conj_ofReal,map_zero,zero_smul,smul_smul]
  module

def localUncertainty (F : Form) (c : ℝ) :=
  ‖Beam.fluctuation F (axis 1)‖ + ‖siteEnergy F c origin‖

theorem axis_energy (F : Form) (c : ℝ) {r : ℝ} (hr : 1 ≤ r) :
    ‖siteEnergy F c (axis r) - (↑(r^2 * F.pp):ℂ) • coherent (axis r)‖ ≤
      localUncertainty F c * r := by
  have hp := zero_lt_one.trans_le hr
  have e := Beam.site_action F c (axis r)
  rw [show Beam.classical F (axis r) = r^2 * F.pp by
    simp [Beam.classical,Form.eval,axis]; ring] at e
  rw [sub_eq_iff_eq_add.mp e,add_assoc,add_sub_cancel_left]
  refine (norm_add_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,
    fluct_axis,norm_smul,Complex.norm_real,Real.norm_of_nonneg hp.le,localUncertainty]
  nlinarith only [mul_le_mul_of_nonneg_left hr (norm_nonneg (siteEnergy F c origin))]

def ringUncertainty (F : Form) (c : ℝ) :=
  localUncertainty F c * circumference / Real.sqrt floorConst

theorem radial_inv {r : ℝ} (hr : 1 ≤ r) : ‖radial r‖⁻¹ ≤ Real.sqrt r / Real.sqrt floorConst := by
  have hp := zero_lt_one.trans_le hr
  have hf := floorConst_pos
  have he := Real.sqrt_le_sqrt (radial_floor hr)
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_div hf.le] at he
  rw [←inv_div]
  exact inv_anti₀ (by positivity) he

theorem ring_energy_bound (F : Form) (c : ℝ) {r : ℝ} (hr : 1 ≤ r) :
    ‖ringEnergy F c r - (↑(r^2 * F.pp):ℂ) • ringState r‖ ≤
      ringUncertainty F c * (r * Real.sqrt r) := by
  rw [ringEnergy,ringState,smul_comm,←smul_sub]
  change ‖(‖radial r‖⁻¹:ℝ) • (spinMean _ - _ • spinMean (coherent (axis r)))‖ ≤ _
  rw [←spin_smul,←spin_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul (radial_inv hr) ((spin_norm _).trans
    (mul_le_mul_of_nonneg_right (axis_energy F c hr) circumference_pos.le))
    (norm_nonneg _) (by positivity)).trans ?_
  rw [ringUncertainty]
  exact le_of_eq (by ring)

#print axioms ring_dual
#print axioms ring_energy_bound

end ADM.Gowdy.Single

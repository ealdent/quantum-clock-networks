import ResponseProbe
import ConformalIntegrated

/-! # The volume multiplier generates the local conformal derivative -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

/-- The trace coefficient here includes the inverse square root of
the volume density in the lapse. -/
def traceDrift (r : R) : Op := br (gravity r) (mult metric.v)

theorem volume_vector (z : Q) (r : R) :
    (kernel (r * region.read z Half.factor)).A z (region.mom z metric.v) =
      (-1/8:ℝ) • region.atPoint z (Conformal.field (Half.lapse r)) := by
  rw [kernel_A,metric_volume_mom,unpack_pack,volume_symbol,mul_one,
    Conformal.read_field,Half.read_lapse]
  funext j
  rcases j with _|⟨i,k⟩
  · exact (show (-1/8:ℝ) • (0:R) = 0 by rw [smul_zero]).symm
  · simp only [pack,Pi.smul_apply,smul_eq_mul]
    apply eval_ext
    intro x
    simp only [map_mul,map_smul,map_ofNat,smul_eq_mul]
    ring

theorem trace_gamma (z : Q) (r : R) (a : L) :
    region.calculus.value z (Half.halfGamma r metric.v a) =
      (-1/8:ℝ) * region.calculus.value z (Conformal.Z (Half.lapse r) a) := by
  rw [Half.halfGamma_at,((normal _ _ _).sym z).on_atom]
  change pairing (region.mom z metric.v)
    ((kernel (r * region.read z Half.factor)).A z (region.mom z a)) = _
  rw [(kernel _).sym,volume_vector,map_smul,smul_eq_mul,← Conformal.avg_Z]
  rfl

theorem trace_action (r : R) (a : L) :
    br (traceDrift r) (mult a) =
      (1/4:ℂ) • mult (Conformal.Z (Half.lapse r) a) := by
  rw [traceDrift,gravity_comm metric.v volume_geom,Half.halfK_double]
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  funext z
  simp only [LinearMap.smul_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
    mult_apply,trace_gamma,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

theorem trace_seed (r : R) : traceDrift r seed = 0 := by
  rw [traceDrift,gravity_comm metric.v volume_geom,br_apply,mult_seed,Half.halfK_atom,
    Half.halfK_seed,map_zero,sub_zero]

theorem trace_volume (r : R) :
    br (traceDrift r) (mult metric.v) = (3/4:ℂ) • mult (Weight.smearedHalf r) := by
  rw [trace_action,Conformal.Z_v]
  have h : 3 * Half.lapse r * metric.v = (3:ℝ) • Weight.smearedHalf r := by
    rw [Half.lapse,Weight.smearedHalf,← Half.factor_volume,Algebra.smul_def,map_ofNat]
    ring
  rw [h,coeff_mult,coeffOp,Complex.ofReal_ofNat,smul_smul]
  congr 1
  ring

theorem trace_curvature (r : R) :
    br (traceDrift r) (mult Conformal.curvature) = (-1/4:ℂ) • mult (curve r) := by
  have hv : mult (Conformal.Z (Half.lapse r) Conformal.curvature) =
      mult ((-1:ℝ) • curve r) := by
    apply mult_by_value
    intro z
    have h := Conformal.action_curvature (Half.lapse r)
    rw [Conformal.action_label] at h
    rw [← ofLabel_eval,h,ofLabel_eval,HJ.value_smul]
    change avg (region.read z (Half.lapse r * Conformal.curvature)) =
      -1 * avg (region.read z (curve r))
    rw [curve,Retarded.read_neg,map_neg]
    ring
  rw [trace_action,hv,coeff_mult,coeffOp,Complex.ofReal_neg,Complex.ofReal_one,smul_smul]
  congr 1
  ring

#print axioms volume_vector
#print axioms trace_gamma
#print axioms trace_action
#print axioms trace_seed
#print axioms trace_volume
#print axioms trace_curvature

end ADM.Quantum.Response

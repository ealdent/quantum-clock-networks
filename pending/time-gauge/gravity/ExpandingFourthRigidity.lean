import ExpandingFourth

/-! # Unrestricted local conformal ambiguity of a geometric counterterm -/
noncomputable section
namespace ADM.Quantum.Response.Fourth
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "A₀" => Conformal.curvature
local notation "v₀" => region.calculus.value

variable {κ c a : ℝ} {P B : L}

/-- Cancellation of the feedback by the linear term of the new phase. -/
def Solves (κ c a : ℝ) (P : L) : Prop :=
  ∀ r, Complex.I • br (carrier κ c r) (mult P) = -feedback a r

theorem particular (κ : ℝ) (h : a*c = -4) : Solves κ c a ((a^3) • density) := by
  intro r
  rw [coeff_mult,coeffOp,Complex.ofReal_pow,right_smul,smul_smul,cancellation h]

theorem metric_scaled {P : L} (h : Geometry P) (s : ℝ) : Geometry (s • P) := by
  intro z p
  rw [HJ.value_smul,HJ.value_smul,h]

private theorem rate_formula (κ c : ℝ) (r : R) (hp : Geometry P) :
    Complex.I • br (carrier κ c r) (mult P) =
      (-(c:ℂ)/4) • mult (Conformal.Z (Half.lapse r) P) := by
  rw [carrier,left_add,core_preserves κ r hp,zero_add,drift,left_smul,trace_action,
    smul_smul,smul_smul]
  congr 1
  linear_combination ((c:ℂ)/4)*Complex.I_sq

theorem localize_trace (z : Q) (f P : L) :
    v₀ z (Conformal.Z (Half.lapse (region.read z f * sigma z)) P) =
      v₀ z (Conformal.Z f P) := by
  change avg (region.read z _) = avg (region.read z _)
  rw [Conformal.avg_Z,Conformal.avg_Z,Conformal.read_field,Conformal.read_field,
    Half.read_lapse,mul_assoc,mul_comm (sigma z),show region.read z Half.factor = nu z from rfl,
    nu_sigma,mul_one]

/-- Testing every fixed ordinary smearing of the half lapse at every
configuration is equivalent to testing every local conformal velocity. -/
theorem rate_iff (κ : ℝ) (hc : c ≠ 0) (hp : Geometry P) (hb : Geometry B) :
    (∀ r, Complex.I • br (carrier κ c r) (mult P) =
        Complex.I • br (carrier κ c r) (mult B)) ↔
      ∀ f, ofLabel (Conformal.Z f P) = ofLabel (Conformal.Z f B) := by
  constructor
  · intro h f
    rw [ofLabel_eq]
    intro z
    rw [← localize_trace z f P,← localize_trace z f B]
    have e := h (region.read z f * sigma z)
    rw [rate_formula κ c _ hp,rate_formula κ c _ hb] at e
    have t := congrArg (fun T : Op => (T seed).val z) e
    simp only [LinearMap.smul_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
      mult_seed,atom_apply] at t
    have hn : -(c:ℂ)/4 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hc)) (by norm_num)
    exact Complex.ofReal_injective (mul_left_cancel₀ hn t)
  · intro h r
    have e := mult_by_value ((ofLabel_eq _ _).mp (h (Half.lapse r)))
    rw [rate_formula κ c _ hp,rate_formula κ c _ hb,e]

theorem solves_iff (h : a*c = -4) (hp : Geometry P) :
    Solves κ c a P ↔ ∀ f, ofLabel (Conformal.Z f (P - (a^3) • density)) = 0 := by
  have hc : c ≠ 0 := by intro h0; rw [h0,mul_zero] at h; norm_num at h
  have e (r : R) := particular κ h r
  unfold Solves
  simp only [← e]
  rw [rate_iff κ hc hp (metric_scaled metric_density (a^3))]
  apply forall_congr'
  intro f
  rw [← Conformal.action_label,← Conformal.action_label,← Conformal.action_label,
    Conformal.integrated_sub,map_sub,sub_eq_zero]

theorem unique (h : a*c = -4) (hp : Geometry P)
    (hw : scaleAt (ofLabel P) = (-1/2:ℝ) • ofLabel P) (hs : Solves κ c a P) :
    ofLabel P = (a^3) • ofLabel density := by
  let B := P - (a^3) • density
  have he : ofLabel (Conformal.Z (region.constant 1) B) = 0 := (solves_iff h hp).mp hs _
  have e := proper_trace 1 B
  have w : scaleAt (ofLabel B) = (-1/2:ℝ) • ofLabel B := by
    unfold B
    rw [Conformal.integrated_sub,map_smul,map_sub,map_smul,hw,density_weight]
    module
  rw [trace_pair,w,he,smul_zero,smul_smul] at e
  have hz := (smul_eq_zero.mp e).resolve_left (by norm_num)
  unfold B at hz
  rw [Conformal.integrated_sub,map_smul] at hz
  exact sub_eq_zero.mp hz

#print axioms particular
#print axioms rate_iff
#print axioms solves_iff
#print axioms unique
end ADM.Quantum.Response.Fourth

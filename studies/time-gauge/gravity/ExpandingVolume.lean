import ExpandingTilt
import ResponseLaw

/-! # Exact removal of the volume term from the dilated constraints -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

def waveNumber (c s : ℝ) := Complex.I * (c:ℂ) * ex s

def volumeTilt (c t : ℝ) := tilt (waveNumber c (2*t)) metric.v
def ricciTilt (a t : ℝ) := tilt (waveNumber a (2/3*t)) Conformal.curvature

def Branch (Λ c : ℝ) := 3*c^2/8 = 2*Λ

def drift (c : ℝ) (r : R) := (Complex.I * (c:ℂ)) • traceDrift r
def carrier (κ c : ℝ) (r : R) := core κ r + drift c r

variable {κ b d c Λ : ℝ} {u : Interaction}

theorem scaled_metric (h : Model u κ b d) (Λ : ℝ) (r : R) (t : ℝ)
    {a : L} (ha : Geometry a) :
    br (scaled t u Λ r) (mult a) = ex (-2*t) • br (gravity r) (mult a) := by
  rw [normal_eq h]
  simp only [source,remnant,cubic,fourth,left_add,left_smul,commute_coeff,br_mult,
    core_preserves κ r ha,smul_zero,add_zero,zero_add]

theorem oscillatory (c t : ℝ) : waveNumber c t * ex (-t) = Complex.I * (c:ℂ) := by
  rw [waveNumber,mul_assoc,ex_add,add_neg_cancel,ex_zero,mul_one]

theorem Branch.cancel (h : Branch Λ c) (s : ℝ) :
    (waveNumber c s ^ 2 / 2) * (ex (-s) * (3/4)) =
      -(ex s * ((2*Λ:ℝ):ℂ)) := by
  have e : (3:ℂ)*c^2/8 = ((2*Λ:ℝ):ℂ) := by
    simpa only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat]
      using congrArg Complex.ofReal h
  rw [← e,show (waveNumber c s ^ 2 / 2) * (ex (-s) * (3/4)) =
    (waveNumber c s * ex (-s)) * waveNumber c s * (3/8) by ring,
    oscillatory,waveNumber]
  linear_combination ((c:ℂ)^2 * ex s * (3/8)) * Complex.I_sq

theorem volume_eq (h : Model u κ b d) (hc : Branch Λ c) (r : R) (t : ℝ) :
    volumeTilt c t (scaled t u Λ r) =
      ex (2/3*t) • mult (curve r) + carrier κ c r +
        ex (-t) • cubic b r + ex (-4/3*t) • mult (gradTerm r) +
        ex (-2*t) • remnant d r := by
  have k : br (scaled t u Λ r) (mult metric.v) = ex (-2*t) • traceDrift r :=
    scaled_metric h _ _ _ volume_geom
  rw [volumeTilt,tilt,k,left_smul,trace_volume,smul_smul (waveNumber c (2*t)),
    smul_smul (ex (-2*t)),smul_smul (waveNumber c (2*t)^2/2),
    show (-2:ℝ)*t = -(2*t) by ring,oscillatory,hc.cancel,normal_eq h,source,coeffOp,
    smul_smul (ex (2*t)),neg_smul (ex (2*t) * ((2*Λ:ℝ):ℂ)) (mult (Weight.smearedHalf r)),carrier,drift,
    show -(2*t) = (-2:ℝ)*t by ring]
  abel

#print axioms scaled_metric
#print axioms oscillatory
#print axioms Branch.cancel
#print axioms volume_eq

end ADM.Quantum.Response

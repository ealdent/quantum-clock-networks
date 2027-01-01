import TensorCubicDriven
import DeSitterTriadVertex

/-! # Exact complex phase of a transported Weyl position insertion -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

def unitAmp (k : ℝ) := Ladder.factor 1 * Real.sqrt (2/k)
def channel (c k : ℝ) : ℂ := -Complex.I * hubble c / k * unitAmp k

theorem unitAmp_sq (hk : 0 < k) : unitAmp k ^ 2 = 1/k := by
  rw [unitAmp,mul_pow,Ladder.factor_sq,Real.sq_sqrt (by positivity)]
  simp
  ring

theorem channel_sq (c : ℝ) (hk : 0 < k) : ‖channel c k‖^2 = hubble c ^ 2 / k ^ 3 := by
  simp only [channel,norm_mul,norm_div,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,div_pow,sq_abs,unitAmp_sq hk]
  ring

theorem rot_phase (c k t : ℝ) :
    Triad.amp c k t = (unitAmp k:ℂ) / size c t *
      ((1:ℂ) - u c k t * Complex.I) * Complex.exp ((k*eta c t:ℝ) * Complex.I) := by
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Triad.amp,Triad.delta,Operator.label,Triad.Q,Triad.P,
    UV.Step.top,UV.Step.bot,UV.Step.adj,frame,comp,shear,rot,modulation,unitAmp,
    mul_zero,zero_add,zero_div,sub_zero,one_mul,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_neg,Complex.ofReal_add,Complex.ofReal_one]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem conformal (hc : c ≠ 0) (k t : ℝ) :
    ((k * eta c t:ℝ):ℂ) * Complex.I = -(k:ℂ) * path c t := by
  have hh := (Complex.ofReal_ne_zero.mp (rate_ne hc))
  rw [path,point,eta,if_neg hh]
  push_cast
  ring

theorem channel_phase (hc : c ≠ 0) (hk : 0 < k) (t : ℝ) :
    Triad.amp c k t = channel c k * profile k (path c t) := by
  have hh := rate_ne hc
  have ha := Complex.ofReal_ne_zero.mpr (size_pos c t).ne'
  have hn := Complex.ofReal_ne_zero.mpr hk.ne'
  rw [rot_phase,conformal hc,profile,← mul_assoc (channel c k)]
  congr 1
  rw [channel,path,point,u]
  push_cast
  field_simp
  linear_combination (unitAmp k:ℂ) * (k:ℂ) * Complex.I_sq

#print axioms unitAmp_sq
#print axioms channel_sq
#print axioms rot_phase
#print axioms channel_phase

end ADM.Quantum.HJ.TensorCubic

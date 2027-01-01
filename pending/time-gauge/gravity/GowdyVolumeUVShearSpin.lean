import GowdyVolumeUVShearBase

/-! # The phase carried by the canonical shear -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate

variable {w a b : ℝ}

def spin (w a b : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  phase (-(theta w a b)) • kick (shearRate w b)
    (transport w a b (kick (-shearRate w a) z))

theorem kick_back (g : ℝ) (z : ℂ × ℂ) : kick g (kick (-g) z) = z := by
  apply Prod.ext <;> simp only [kick,Complex.ofReal_neg] <;> ring

theorem spin_self (w a : ℝ) (z : ℂ × ℂ) : spin w a a z = z := by
  rw [spin,transport_self,kick_back,theta,sub_self,zero_div,neg_zero,phase_zero,one_smul]

theorem theta_deriv (w a b : ℝ) :
    HasDerivAt (theta w a) (shearRate w b / 4) b := by
  refine (((hasDerivAt_id' b).neg.exp.const_sub (Real.exp (-a))).div_const
    (4*w)).congr_deriv ?_
  simp only [Pi.neg_apply,shearRate]
  ring

theorem spin_phase_deriv (w a b : ℝ) :
    HasDerivAt (fun t => phase (-theta w a t))
      ((-Complex.I * (shearRate w b:ℂ)/4) * phase (-theta w a b)) b := by
  refine (((theta_deriv w a b).neg.ofReal_comp.mul_const Complex.I).cexp).congr_deriv ?_
  simp only [phase,Pi.neg_apply,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_ofNat]
  ring

theorem shear_mul_c (hw : w ≠ 0) (b : ℝ) :
    (shearRate w b:ℂ) * ((w:ℂ) * (Real.exp b:ℂ)) = 1 := by
  exact_mod_cast shearRate_mul hw b

theorem first_eq {d W : ℂ} (h : d*W = 1) (x y : ℂ) :
    y/2 - ((Complex.I * -d / 2)*(x+y) + Complex.I*d/2*(y/2+(x/2-Complex.I*W*y))) =
      Complex.I*d/4*(x+y) := by
  linear_combination (norm := ring1) (-y/2)*h + (d*W*y/2)*Complex.I_sq

theorem second_eq {d W : ℂ} (h : d*W = 1) (x y : ℂ) :
    x/2-Complex.I*W*y + ((Complex.I * -d / 2)*(x+y) +
      Complex.I*d/2*(y/2+(x/2-Complex.I*W*y))) =
      -Complex.I*W*(y+Complex.I*d/2*(x+y))-Complex.I*d/4*(x+y) := by
  linear_combination (norm := ring1) (-x/2)*h + (d*W*x/2)*Complex.I_sq

#print axioms spin
#print axioms kick_back
#print axioms spin_self
#print axioms theta_deriv
#print axioms spin_phase_deriv
#print axioms shear_mul_c
#print axioms first_eq
#print axioms second_eq

end ADM.Gowdy.VolumeUV

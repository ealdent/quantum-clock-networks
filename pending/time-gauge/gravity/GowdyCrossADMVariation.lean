import GowdyCrossADMAction

/-! # All partial derivatives of the two-polarization Hamiltonian

The length velocity is L times the velocity of log L. The radius R is
independent, so these formulas also give the explicit area dependence.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Canonical
open Real
set_option maxHeartbeats 1350000
set_option maxRecDepth 3200

def dQ (L R q m w : ℝ) :=
  L*q/(4*R^2) + 2/√R * (gradient L R q w - motion L R q m)
def dP (L p : ℝ) := p/L
def dA (L a : ℝ) := a/L
def dM (L R q m : ℝ) := R*exp (-(2*(q/√R)))*m/L^3
def dW (L R q w : ℝ) := L*exp (2*(q/√R))*w/R
def dLog (L R q p a m w : ℝ) :=
  -(p^2+a^2)/(2*L) + L*q^2/(8*R^2) - 3*motion L R q m + gradient L R q w
def dRadius (L R q m w : ℝ) :=
  -L*q^2/(4*R^3) + (1 + q/√R)*(motion L R q m - gradient L R q w)/R

def firstVariation (L R q p a m w dl dr dq dp da dm dw : ℝ) :=
  dLog L R q p a m w * dl + dRadius L R q m w * dr +
  dQ L R q m w * dq + dP L p * dp + dA L a * da + dM L R q m * dm + dW L R q w * dw

variable {L R q p a m w : ℝ → ℝ} {t dl dr dq dp da dm dw : ℝ}

private theorem angle_deriv (hR : 0 < R t)
    (hr : HasDerivAt R dr t) (hq : HasDerivAt q dq t) :
    HasDerivAt (fun s => q s / √(R s)) (dq/√(R t) - q t/√(R t) * dr / (2*R t)) t := by
  have hs := sqrt_pos.mpr hR
  refine (hq.div (hr.sqrt hR.ne') hs.ne').congr_deriv ?_
  field_simp
  rw [sq_sqrt hR.le]
  ring

private theorem motion_deriv (hL : 0 < L t) (hR : 0 < R t)
    (hl : HasDerivAt L (L t * dl) t) (hr : HasDerivAt R dr t)
    (hq : HasDerivAt q dq t) (hm : HasDerivAt m dm t) :
    HasDerivAt (fun s => motion (L s) (R s) (q s) (m s))
      (motion (L t) (R t) (q t) (m t) *
        (-3*dl + (1+q t/√(R t))*dr/R t - 2/√(R t)*dq) +
        dM (L t) (R t) (q t) (m t) * dm) t := by
  have he := ((angle_deriv hR hr hq).const_mul 2).neg.exp
  refine (((hr.mul he).mul (hm.pow 2)).div ((hl.pow 3).const_mul 2)
    (show 2*L t^3 ≠ 0 by positivity)).congr_deriv ?_
  have hs := sqrt_pos.mpr hR
  simp only [motion,dM,Pi.neg_apply,Pi.mul_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  ring

private theorem gradient_deriv (hR : 0 < R t)
    (hl : HasDerivAt L (L t * dl) t) (hr : HasDerivAt R dr t)
    (hq : HasDerivAt q dq t) (hw : HasDerivAt w dw t) :
    HasDerivAt (fun s => gradient (L s) (R s) (q s) (w s))
      (gradient (L t) (R t) (q t) (w t) *
        (dl - (1+q t/√(R t))*dr/R t + 2/√(R t)*dq) +
        dW (L t) (R t) (q t) (w t) * dw) t := by
  have he := ((angle_deriv hR hr hq).const_mul 2).exp
  refine (((hl.mul he).mul (hw.pow 2)).div (hr.const_mul 2)
    (show 2*R t ≠ 0 by positivity)).congr_deriv ?_
  have hs := sqrt_pos.mpr hR
  simp only [gradient,dW,Pi.mul_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  ring

private theorem first_deriv (hL : 0 < L t) (hR : 0 < R t)
    (hl : HasDerivAt L (L t * dl) t) (hr : HasDerivAt R dr t)
    (hq : HasDerivAt q dq t) (hp : HasDerivAt p dp t) (ha : HasDerivAt a da t) :
    HasDerivAt (fun s => ArealCanonical.energy (L s) (R s) (q s) (p s) (a s))
      ((-(p t^2+a t^2)/(2*L t) + L t*q t^2/(8*R t^2)) * dl -
      L t*q t^2/(4*R t^3) * dr + L t*q t/(4*R t^2) * dq +
      dP (L t) (p t)*dp + dA (L t) (a t)*da) t := by
  have he := ((hl.pow 2).mul (hq.pow 2)).div ((hr.pow 2).const_mul 4)
    (show 4*R t^2 ≠ 0 by positivity)
  refine ((((hp.pow 2).add (ha.pow 2)).add he).div (hl.const_mul 2)
    (show 2*L t ≠ 0 by positivity)).congr_deriv ?_
  simp only [dP,dA,Pi.mul_apply,Pi.add_apply,Pi.div_apply,Pi.pow_apply,Nat.cast_ofNat,
    Nat.reduceSub,pow_one]
  field_simp
  ring

theorem energy_deriv (hL : 0 < L t) (hR : 0 < R t)
    (hl : HasDerivAt L (L t * dl) t) (hr : HasDerivAt R dr t)
    (hq : HasDerivAt q dq t) (hp : HasDerivAt p dp t) (ha : HasDerivAt a da t)
    (hm : HasDerivAt m dm t) (hw : HasDerivAt w dw t) :
    HasDerivAt (fun s => energy (L s) (R s) (q s) (p s) (a s) (m s) (w s))
      (firstVariation (L t) (R t) (q t) (p t) (a t) (m t) (w t) dl dr dq dp da dm dw) t := by
  refine (((first_deriv hL hR hl hr hq hp ha).add (motion_deriv hL hR hl hr hq hm)).add
    (gradient_deriv hR hl hr hq hw)).congr_deriv ?_
  unfold firstVariation dLog dRadius dQ
  ring

theorem flux_deriv (hp : HasDerivAt p dp t) (ha : HasDerivAt a da t)
    (hm : HasDerivAt m dm t) (hw : HasDerivAt w dw t) :
    HasDerivAt (fun s => flux (p s) (a s) (m s) (w s))
      (dp * a t + p t * da + (dm * w t + m t * dw)) t :=
  (hp.mul ha).add (hm.mul hw)

#print axioms dQ
#print axioms dP
#print axioms dA
#print axioms dM
#print axioms dW
#print axioms dLog
#print axioms dRadius
#print axioms firstVariation
#print axioms energy_deriv
#print axioms flux_deriv
end ADM.Gowdy.Cross.Canonical

import GowdyCrossRicciBase

/-! # Energy balance and the second-order base equation

The base equation is derived on the open time domain from the two
constraint identities. No extra equation on γ is imposed.
-/
noncomputable section
namespace ADM.Gowdy.Cross
open Real
set_option maxHeartbeats 1100000
set_option maxRecDepth 2500

def secondary (φ ψ γ : Field) (p : ℝ × ℝ) :=
  Gowdy.secondary φ γ p - weight φ p * (dt ψ p^2 - dx ψ p^2) / 2

variable {φ ψ γ : Field} (hφ : Regular φ) (hψ : Regular ψ) (p : ℝ × ℝ) (hp : 0 < p.1)

theorem weight_eq (φ : Field) : weight φ p = fiberZ φ p / fiberY φ p := by
  rw [weight,fiberZ,fiberY,two_mul,exp_add,exp_neg]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

include hp in
theorem ratioZ_eq (φ γ : Field) : ratioZ φ γ p = ratioY φ γ p * weight φ p := by
  have hy := (fiberY_pos φ p hp).ne'
  have ha := (base_pos φ γ p).ne'
  rw [ratioZ,ratioY,weight_eq]
  field_simp

include hφ hp

theorem weight_t :
    HasDerivAt (fun t => weight φ (t,p.2))
      (2 * (dt φ p - 1/p.1) * weight φ p) p.1 := by
  have ht := ((hφ.t p hp).const_mul 2).exp.div ((hasDerivAt_id' p.1).pow 2)
    (sq_pos_of_pos hp).ne'
  convert ht using 1
  simp only [weight,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  field_simp

theorem weight_x :
    HasDerivAt (fun x => weight φ (p.1,x))
      (2 * dx φ p * weight φ p) p.2 := by
  convert ((hφ.x p hp).const_mul 2).exp.div_const (p.1^2) using 1
  unfold weight
  ring

private theorem henergy :
    HasDerivAt (fun t => energy φ (t,p.2)) (dt (energy φ) p) p.1 :=
  (((hasDerivAt_id' p.1).div_const 2).mul
    (((hφ.tt p hp).pow 2).add ((hφ.tx p hp).pow 2))).differentiableAt.hasDerivAt

private theorem hflux :
    HasDerivAt (fun x => flux φ (p.1,x)) (dx (flux φ) p) p.2 :=
  (((hφ.xt p hp).const_mul p.1).mul (hφ.xx p hp)).differentiableAt.hasDerivAt

include hψ

/-- An identity for arbitrary regular fields, including fields off shell. -/
theorem density_current :
    dt (density φ ψ) p - dx (current φ ψ) p =
      (dx φ p ^ 2 - dt φ p ^ 2)/2 + weight φ p * (dt ψ p^2 - dx ψ p^2)/2 +
      p.1 * dt φ p * first φ ψ p + p.1 * weight φ p * dt ψ p * second φ ψ p := by
  have ht : dt (density φ ψ) p = dt (energy φ) p +
      (2 * (dt φ p - 1/p.1) * weight φ p * energy ψ p +
        weight φ p * dt (energy ψ) p) :=
    ((henergy hφ p hp).add ((weight_t hφ p hp).mul (henergy hψ p hp))).deriv
  have hx : dx (current φ ψ) p = dx (flux φ) p +
      (2 * dx φ p * weight φ p * flux ψ p + weight φ p * dx (flux ψ) p) :=
    ((hflux hφ p hp).add ((weight_x hφ p hp).mul (hflux hψ p hp))).deriv
  rw [ht,hx,sub_eq_iff_eq_add.mp (energy_flux hφ p hp),
    sub_eq_iff_eq_add.mp (energy_flux hψ p hp)]
  simp only [first,second,energy,flux]
  field_simp
  ring

theorem Equations.secondary_eq (h : Equations φ ψ γ) : secondary φ ψ γ p = 0 := by
  have ht := dt_congr (f := dt γ) (g := density φ ψ) (fun q hq => (h q hq).2.2.1) p hp
  have hx := dx_congr (f := dx γ) (g := current φ ψ) (fun q hq => (h q hq).2.2.2) p hp
  rw [secondary,Gowdy.secondary,ht,hx,density_current hφ hψ p hp,
    (h p hp).1,(h p hp).2.1]
  ring

#print axioms secondary
#print axioms weight_eq
#print axioms ratioZ_eq
#print axioms weight_t
#print axioms weight_x
#print axioms density_current
#print axioms Equations.secondary_eq

end ADM.Gowdy.Cross

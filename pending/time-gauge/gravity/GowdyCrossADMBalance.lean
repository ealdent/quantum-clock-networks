import GowdyCrossADMMotion

/-! # The nonlinear compatibility identity

For arbitrary regular fields the curl of the constraint one-form is the
sum of the two wave residuals against their spatial derivatives. With the
spatial reconstruction imposed, the remaining time residual is constant
in space on each slice.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Canonical
open Real
set_option maxHeartbeats 950000
set_option maxRecDepth 2600

def Waves (φ ψ : Field) : Prop :=
  ∀ p : ℝ × ℝ, 0 < p.1 → first φ ψ p = 0 ∧ second φ ψ p = 0

def Spatial (φ ψ γ : Field) : Prop :=
  ∀ p : ℝ × ℝ, 0 < p.1 → dx γ p = current φ ψ p

def residual (φ ψ γ : Field) (p : ℝ × ℝ) := dt γ p - density φ ψ p

variable {φ ψ γ : Field} {t : ℝ}

private theorem flux_t (hφ : Regular φ) (p : ℝ × ℝ) (hp : 0 < p.1) :
    HasDerivAt (fun t => Gowdy.flux φ (t,p.2)) (dt (Gowdy.flux φ) p) p.1 :=
  (((hasDerivAt_id' p.1).mul (hφ.tt p hp)).mul (hφ.tx p hp)).differentiableAt.hasDerivAt

private theorem energy_x (hφ : Regular φ) (p : ℝ × ℝ) (hp : 0 < p.1) :
    HasDerivAt (fun x => Gowdy.energy φ (p.1,x)) (dx (Gowdy.energy φ) p) p.2 :=
  ((((hφ.xt p hp).pow 2).add ((hφ.xx p hp).pow 2)).const_mul (p.1/2)).differentiableAt.hasDerivAt

theorem density_x (hφ : Regular φ) (hψ : Regular ψ) (p : ℝ × ℝ) (hp : 0 < p.1) :
    HasDerivAt (fun x => density φ ψ (p.1,x)) (dx (density φ ψ) p) p.2 :=
  ((energy_x hφ p hp).add
    ((weight_x hφ p hp).mul (energy_x hψ p hp))).differentiableAt.hasDerivAt

theorem current_density (hφ : Regular φ) (hψ : Regular ψ) (p : ℝ × ℝ) (hp : 0 < p.1) :
    dt (current φ ψ) p - dx (density φ ψ) p =
      p.1 * dx φ p * first φ ψ p + p.1 * weight φ p * dx ψ p * second φ ψ p := by
  have ht : dt (current φ ψ) p = dt (Gowdy.flux φ) p +
      (2 * (dt φ p - 1/p.1) * weight φ p * Gowdy.flux ψ p +
        weight φ p * dt (Gowdy.flux ψ) p) :=
    ((flux_t hφ p hp).add ((weight_t hφ p hp).mul (flux_t hψ p hp))).deriv
  have hx : dx (density φ ψ) p = dx (Gowdy.energy φ) p +
      (2 * dx φ p * weight φ p * Gowdy.energy ψ p + weight φ p * dx (Gowdy.energy ψ) p) :=
    ((energy_x hφ p hp).add ((weight_x hφ p hp).mul (energy_x hψ p hp))).deriv
  rw [ht,hx,sub_eq_iff_eq_add.mp (flux_energy hφ p hp),
    sub_eq_iff_eq_add.mp (flux_energy hψ p hp)]
  simp only [first,second,Gowdy.energy,Gowdy.flux]
  ring

theorem Waves.closed (hw : Waves φ ψ) (hφ : Regular φ) (hψ : Regular ψ)
    (p : ℝ × ℝ) (hp : 0 < p.1) : dt (current φ ψ) p = dx (density φ ψ) p := by
  apply sub_eq_zero.mp
  rw [current_density hφ hψ p hp,(hw p hp).1,(hw p hp).2,mul_zero,mul_zero,add_zero]

theorem residual_x (hφ : Regular φ) (hψ : Regular ψ) (hγ : Regular γ)
    (hw : Waves φ ψ) (hs : Spatial φ ψ γ) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y => residual φ ψ γ (t,y)) 0 x := by
  refine ((hγ.xt (t,x) ht).sub (density_x hφ hψ (t,x) ht)).congr_deriv ?_
  rw [← hγ.mixed (t,x) ht,dt_congr (f := dx γ) (g := current φ ψ) hs _ ht,
    hw.closed hφ hψ _ ht,sub_self]

theorem residual_const (hφ : Regular φ) (hψ : Regular ψ) (hγ : Regular γ)
    (hw : Waves φ ψ) (hs : Spatial φ ψ γ) (ht : 0 < t) (x y : ℝ) :
    residual φ ψ γ (t,x) = residual φ ψ γ (t,y) := by
  have hd := residual_x hφ hψ hγ hw hs ht
  exact is_const_of_deriv_eq_zero (f := fun z => residual φ ψ γ (t,z))
    (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) x y

#print axioms Waves
#print axioms Spatial
#print axioms residual
#print axioms density_x
#print axioms current_density
#print axioms Waves.closed
#print axioms residual_x
#print axioms residual_const
end ADM.Gowdy.Cross.Canonical

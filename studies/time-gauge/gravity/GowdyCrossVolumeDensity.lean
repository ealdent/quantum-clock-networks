import GowdyCrossADM
import GowdyCrossVolumeClock

/-! # Spatial determinant and its exact logarithmic derivative

The off-diagonal entries cancel in the determinant of the two-dimensional
orbit block. Its dynamics still contributes to the rate through the
constraint on the time derivative of γ. -/

noncomputable section
namespace ADM.Gowdy.Cross.Volume
open Real Filter Set
open scoped Topology
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 3000

variable {L s t : ℝ} {p : ℝ × ℝ} {φ ψ γ : Field}

def rho (L : ℝ) (φ γ : Field) : Field := fun p =>
  L * √L * (p.1 * exp ((γ p - φ p)/2))

def rate (φ ψ : Field) : Field := fun p =>
  3/4 + ((p.1 * dt φ p - 1)^2 + p.1^2 * (dx φ p)^2 +
    exp (2*φ p) * ((dt ψ p)^2 + (dx ψ p)^2))/4

def pointLog (L : ℝ) (φ γ : Field) (x τ : ℝ) :=
  log (rho L φ γ (exp τ,x))

theorem rho_volume (hL : 0 < L) (φ ψ γ : Field) (hp : 0 < p.1) :
    rho L φ γ p = Canonical.volume L φ ψ γ p := by
  rw [rho,Canonical.volume,Canonical.det_eq,
    sqrt_mul (mul_pos hL (base_pos φ γ p)).le,sqrt_sq (mul_pos hL hp).le,
    sqrt_mul hL.le,base,exp_half]
  ring

theorem rho_det (hL : 0 < L) (φ ψ γ : Field) (hp : 0 < p.1) :
    rho L φ γ p ^ 2 = det (Canonical.spatial L φ ψ γ p) := by
  rw [rho_volume hL φ ψ γ hp,Canonical.volume,sq_sqrt (Canonical.det_pos hL φ ψ γ hp).le]

theorem rho_pos (hL : 0 < L) (φ γ : Field) (hp : 0 < p.1) : 0 < rho L φ γ p :=
  mul_pos (mul_pos hL (sqrt_pos.mpr hL)) (mul_pos hp (exp_pos _))

theorem rho_smooth (L : ℝ) (hφ : Smooth2 φ) (hγ : Smooth2 γ) : Smooth1 (rho L φ γ) := by
  intro p hp
  have h := (hγ.at_point p hp).sub (hφ.at_point p hp)
  exact contDiffAt_const.mul (contDiffAt_fst.mul
    (((h.of_le (m := 1) (by norm_num)).div_const 2).exp))

theorem rate_lower (φ ψ : Field) (p : ℝ × ℝ) : 3/4 ≤ rate φ ψ p := by
  unfold rate
  exact le_add_of_nonneg_right (by positivity)

theorem rate_eq (h : Equations φ ψ γ) (hp : 0 < p.1) :
    rate φ ψ p = 1 + p.1 * ((dt γ p - dt φ p)/2) := by
  rw [(h p hp).2.2.1,rate,density,Gowdy.energy,Gowdy.energy,weight]
  field_simp
  ring

theorem rho_rate (L : ℝ) (hφ : Smooth2 φ) (hγ : Smooth2 γ)
    (h : Equations φ ψ γ) (hp : 0 < p.1) :
    dt (rho L φ γ) p * p.1 = rho L φ γ p * rate φ ψ p := by
  have hd : dt (rho L φ γ) p = L * √L * (1 * exp ((γ p - φ p)/2) +
      p.1 * (exp ((γ p - φ p)/2) * ((dt γ p - dt φ p)/2))) :=
    (((hasDerivAt_id' p.1).mul
      ((((hγ.regular.t p hp).sub (hφ.regular.t p hp)).div_const 2).exp)).const_mul _).deriv
  rw [hd,rate_eq h hp,rho]
  ring

theorem pointLog_rate (hL : 0 < L) (hφ : Smooth2 φ) (hγ : Smooth2 γ)
    (h : Equations φ ψ γ) (x τ : ℝ) :
    HasDerivAt (pointLog L φ γ x) (rate φ ψ (exp τ,x)) τ := by
  have hp : 0 < (exp τ,x).1 := exp_pos τ
  have hr := rho_pos hL φ γ hp
  have he := (rho_smooth L hφ hγ).t (exp τ,x) hp
  have ht := he.comp τ (Real.hasDerivAt_exp τ)
  change HasDerivAt (fun u => rho L φ γ (exp u,x))
    (dt (rho L φ γ) (exp τ,x) * exp τ) τ at ht
  refine (ht.log hr.ne').congr_deriv ?_
  rw [rho_rate L hφ hγ h hp,mul_div_cancel_left₀ _ hr.ne']

theorem point_clock (hL : 0 < L) (hφ : Smooth2 φ) (hγ : Smooth2 γ)
    (h : Equations φ ψ γ) (x : ℝ) : Clock (pointLog L φ γ x) := by
  intro τ
  rw [(pointLog_rate hL hφ hγ h x τ).deriv]
  exact rate_lower _ _ _

#print axioms rho
#print axioms rate
#print axioms pointLog
#print axioms rho_volume
#print axioms rho_det
#print axioms rho_pos
#print axioms rho_smooth
#print axioms rate_lower
#print axioms rate_eq
#print axioms rho_rate
#print axioms pointLog_rate
#print axioms point_clock

end ADM.Gowdy.Cross.Volume

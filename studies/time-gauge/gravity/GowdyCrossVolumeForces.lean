import GowdyCrossVolumeDifferential

/-! # The shifted wave variables satisfy the velocity and force equations -/
noncomputable section
namespace ADM.Gowdy.Cross.VolumeForm
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Real Canonical
open ArealForm (u)
variable {ε L t : ℝ} {φ ψ γ : Field}

def qVelocity (k p : ℝ) := 1+4*π/k*p

def shapeVelocity (k R q m : ℝ) := 4*π/k*R^2*exp (-(2*q))*m

def qForce (k R q qxx m w : ℝ) :=
  4*π/k * (R^2*qxx + R^2*exp (-(2*q))*m^2 - exp (2*q)*w^2)

def shapeForce (k q a w wxx : ℝ) := 4*π/k*exp (2*q)*(wxx+2*a*w)

theorem kinematic (hε : ε^2 = 1) (hL : 0 < L) (ht : 0 < t)
    (φ ψ : Field) (x : ℝ) :
    qVelocity (4*π*ε*L) (shiftedP ε L φ (t,x)) = t * dt φ (t,x) ∧
    shapeVelocity (4*π*ε*L) (L*t) (shiftedQ L φ (t,x)) (M ε L φ ψ (t,x)) =
      t * dt ψ (t,x) := by
  have hn : ε ≠ 0 := by intro h; simp [h] at hε
  rw [qVelocity,shapeVelocity,shiftedP,u,M,v,shiftedQ,exp_neg,
    mul_add (2 : ℝ) (φ (t,x)) (log L),exp_add,two_mul (log L),exp_add,exp_log hL]
  dsimp only
  constructor <;> field_simp
  ring

theorem p_rate (hφ : Regular φ) (ht : 0 < t) (ε L x : ℝ) :
    HasDerivAt (fun s => shiftedP ε L φ (s,x))
      (ε*L*(dt φ (t,x) + t * dt (dt φ) (t,x))) t := by
  refine ((((hasDerivAt_id' t).mul (hφ.tt (t,x) ht)).sub_const 1).const_mul (ε*L)).congr_deriv ?_
  dsimp only
  ring

theorem m_rate (hφ : Regular φ) (hψ : Regular ψ) (ht : 0 < t) (ε L x : ℝ) :
    HasDerivAt (fun s => M ε L φ ψ (s,x))
      (ε*L*exp (2*φ (t,x))/t*(dt (dt ψ) (t,x)
        +(2*dt φ (t,x)-1/t)*dt ψ (t,x))) t := by
  refine ((((((hφ.t (t,x) ht).const_mul 2).exp).div (hasDerivAt_id' t) ht.ne').mul
    (hψ.tt (t,x) ht)).const_mul (ε*L)).congr_deriv ?_
  simp only [Pi.div_apply]
  field_simp
  ring

theorem forces (hε : ε^2 = 1) (hL : 0 < L) (ht : 0 < t) (he : Equations φ ψ γ)
    (x : ℝ) :
    qForce (4*π*ε*L) (L*t) (shiftedQ L φ (t,x)) (dx (dx φ) (t,x))
      (M ε L φ ψ (t,x)) (dx ψ (t,x)) =
        t*(ε*L*(dt φ (t,x) + t * dt (dt φ) (t,x))) ∧
    shapeForce (4*π*ε*L) (shiftedQ L φ (t,x)) (dx φ (t,x)) (dx ψ (t,x))
      (dx (dx ψ) (t,x)) =
        t*(ε*L*exp (2*φ (t,x))/t*(dt (dt ψ) (t,x)
          +(2*dt φ (t,x)-1/t)*dt ψ (t,x))) := by
  have hn : ε ≠ 0 := by intro h; simp [h] at hε
  obtain ⟨h₁,h₂,_⟩ := he (t,x) ht
  have h₃ : 4*π/(4*π*ε*L) = ε/L := by field_simp; nlinarith
  simp only [first,second,wave,weight] at h₁ h₂
  simp only [shapeForce,qForce,h₃,M,v,shiftedQ,exp_neg,mul_add (2 : ℝ) (φ (t,x)) (log L),
    exp_add,two_mul (log L),exp_log hL,mul_pow,hε]
  constructor
  · field_simp at h₁ ⊢
    linear_combination -h₁
  · field_simp at h₂ ⊢
    linear_combination -h₂

#print axioms kinematic
#print axioms p_rate
#print axioms m_rate
#print axioms forces

end ADM.Gowdy.Cross.VolumeForm

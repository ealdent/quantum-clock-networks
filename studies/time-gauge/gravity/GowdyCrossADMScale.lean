import GowdyCrossADMEquations

/-! # Hamilton equation for the log-length momentum

The same integrated metric observable as in the polarized system evolves
under a different force. Its negative log-length derivative at fixed
canonical data counts the two nonlinear energy terms with weights 3 and −1.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Canonical
open Cauchy Real
open ArealCanonical (Q P)
open ArealForm (u)
open ArealReduction (integrand piAt)
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000

variable {L R ε : ℝ} {φ ψ γ : Field} {d j : Data}

theorem piAt_eq (ε L R : ℝ) (φ γ : Field) :
    piAt ε L φ γ R =
      ∫ x in 0..2*π, logMomentum ε L (γ (R/L,x)) (φ (R/L,x)) (u φ (R/L,x)) := by
  rw [piAt,total,zero_add,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  unfold integrand logMomentum
  ring

theorem Slice.scale_eq (h : Slice ε L R φ ψ d j) (hε : ε^2 = 1)
    (hL : 0 < L) (hR : 0 < R) (hφ : Regular φ) (x : ℝ) :
    scaleSlope L R d j x =
      -Gowdy.energy φ (R/L,x) - φ (R/L,x) * dt φ (R/L,x)/2 -
        weight φ (R/L,x) * (R/L/2 * (3*dt ψ (R/L,x)^2 - dx ψ (R/L,x)^2)) := by
  have hm := motion_eq hε hL (z := (R/L,x)) (div_pos hR hL) φ ψ
  have hw := gradient_eq hL (z := (R/L,x)) (div_pos hR hL) φ ψ
  simp only [mul_div_cancel₀ _ hL.ne'] at hm hw
  rw [scaleSlope,dLog,h.q,h.p,h.qx hL hR hφ,h.m,h.yx,hm,hw]
  simp only [P,Q,u,Gowdy.energy,mul_pow,div_pow,hε,Real.sq_sqrt hR.le]
  field_simp
  ring

theorem Slice.pi_rate (h : Slice ε L R φ ψ d j) (hε : ε^2 = 1)
    (hL : 0 < L) (hR : 0 < R) (hφ : Regular φ) (hγ : Regular γ)
    (he : Equations φ ψ γ) (x : ℝ) :
    dt (integrand ε φ γ) (R/L,x) =
      -ε * scaleSlope L R d j x + ε*(R/L) * dx (dx φ) (R/L,x) := by
  have ht := div_pos hR hL
  have hd := ((((hγ.t (R/L,x) ht).add
    ((hasDerivAt_id' (R/L)).mul (hφ.tt (R/L,x) ht))).sub_const 2).add
      (((hφ.t (R/L,x) ht).pow 2).div_const 4)).const_mul ε
  refine hd.deriv.trans ?_
  have hw := (he (R/L,x) ht).1
  rw [first,wave] at hw
  have h₂ : dt (dt φ) (R/L,x) =
      dx (dx φ) (R/L,x) - dt φ (R/L,x)/(R/L) +
      weight φ (R/L,x) * (dt ψ (R/L,x)^2 - dx ψ (R/L,x)^2) := by
    dsimp only at hw
    linarith
  rw [h.scale_eq hε hL hR hφ,(he (R/L,x) ht).2.2.1,density,h₂]
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Gowdy.energy]
  field_simp
  ring

theorem Slice.integrated_force (h : Slice ε L R φ ψ d j) (hε : ε^2 = 1)
    (hL : 0 < L) (hR : 0 < R) (hφ : Smooth2 φ) (hγ : Regular γ)
    (he : Equations φ ψ γ) (hf : Periodic φ) :
    total (dt (integrand ε φ γ)) (R/L) 0 = -deriv (energyAt ε R d j) (log L) := by
  have ht := div_pos hR hL
  have hc : Continuous (fun x => dx (dx φ) (R/L,x)) := space_cont hφ.first_x.dx_cont ht
  have hx := hf.space hφ.regular _ ht 0
  rw [zero_add] at hx
  have hz : (∫ x in 0..2*π, dx (dx φ) (R/L,x)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => dx φ (R/L,x))
      (fun x _ => hφ.regular.xx (R/L,x) ht) (hc.intervalIntegrable _ _),hx,sub_self]
  rw [total,zero_add,(scale_rate hL hR ε d j).deriv]
  simp_rw [h.pi_rate hε hL hR hφ.regular hγ he]
  rw [intervalIntegral.integral_add
    ((continuous_const.mul (scale_cont L R d j)).intervalIntegrable _ _)
    ((continuous_const.mul hc).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,hz,mul_zero,add_zero,neg_mul]

theorem Slice.backreaction (h : Slice ε L R φ ψ d j) (hε : ε^2 = 1)
    (hL : 0 < L) (hR : 0 < R) (hφ : Smooth2 φ) (hγ : Smooth2 γ)
    (he : Equations φ ψ γ) (hf : Periodic φ) :
    HasDerivAt (piAt ε L φ γ) (-deriv (energyAt ε R d j) (log L)) R := by
  have hc := (ArealReduction.total_rate (ArealReduction.pi_smooth hφ hγ ε)
    (div_pos hR hL)).comp R ((hasDerivAt_id' R).div_const L)
  have ht := hc.const_mul L
  rw [h.integrated_force hε hL hR hφ hγ.regular he hf] at ht
  convert ht using 1
  field_simp

#print axioms piAt_eq
#print axioms Slice.scale_eq
#print axioms Slice.pi_rate
#print axioms Slice.integrated_force
#print axioms Slice.backreaction
end ADM.Gowdy.Cross.Canonical

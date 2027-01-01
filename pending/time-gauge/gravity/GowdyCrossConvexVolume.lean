import GowdyCrossConvexHomogeneous
import GowdyCrossNoetherMean

/-! # Mean logarithmic spatial volume

We average the logarithm of the ADM volume density in the areal
coordinate. This is the logarithm of the geometric mean of the density.
It is a different functional from the logarithm of integrated volume.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Convex
open Real Canonical Set
open Noether (circle logMean mean_rate mean_acceleration scalar_smooth)
set_option maxHeartbeats 900000
set_option maxRecDepth 2800

def logVolume (L : ℝ) (φ ψ γ : Field) (τ : ℝ) : ℝ :=
  (∫ x in 0..2*π, log (volume L φ ψ γ (exp τ,x))) / (2*π)

def spatialPower (φ ψ : Field) (p : ℝ × ℝ) :=
  dx φ p ^ 2 + weight φ p * dx ψ p ^ 2

variable {φ ψ γ : Field} {L s t : ℝ}

theorem log_volume_point (hL : 0 < L) (φ ψ γ : Field) (τ x : ℝ) :
    log (volume L φ ψ γ (exp τ,x)) =
      3/2 * log L + τ + (γ (exp τ,x) - φ (exp τ,x))/2 := by
  have ht := exp_pos τ
  rw [volume,log_sqrt (det_pos hL φ ψ γ (p := (exp τ,x)) ht).le,det_eq]
  dsimp only
  have hp := base_pos φ γ (exp τ,x)
  rw [log_mul (mul_pos hL hp).ne' (sq_pos_of_pos (mul_pos hL ht)).ne',
    log_mul hL.ne' hp.ne',log_pow,log_mul hL.ne' ht.ne',log_exp,base,log_exp]
  push_cast
  ring

theorem logVolume_eq (hL : 0 < L) (hφ : Smooth2 φ) (ψ : Field) (hγ : Smooth2 γ) :
    logVolume L φ ψ γ = fun τ => 3/2 * log L + τ + (logMean γ τ - logMean φ τ)/2 := by
  funext τ
  have hf := space_cont (scalar_smooth hφ).cont (exp_pos τ)
  have hg := space_cont (scalar_smooth hγ).cont (exp_pos τ)
  have hp := pi_pos
  simp only [logVolume,log_volume_point hL,logMean,circle]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (((hg.sub hf).div_const 2).intervalIntegrable _ _),intervalIntegral.integral_div,
    intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  field_simp

theorem gamma_rate (hγ : Smooth2 γ) (he : Equations φ ψ γ) (τ : ℝ) :
    HasDerivAt (logMean γ) (E φ ψ (exp τ) / (2*π)) τ := by
  refine (mean_rate hγ τ).congr_deriv ?_
  simp only [circle,Noether.momentum,E,fun x => (he (exp τ,x) (exp_pos τ)).2.2.1,
    intervalIntegral.integral_const_mul]

theorem logVolume_rate (hL : 0 < L) (hφ : Smooth2 φ) (hγ : Smooth2 γ)
    (he : Equations φ ψ γ) (τ : ℝ) :
    HasDerivAt (logVolume L φ ψ γ)
      (1 + (E φ ψ (exp τ) / (2*π) - deriv (logMean φ) τ)/2) τ := by
  rw [logVolume_eq hL hφ ψ hγ]
  exact ((hasDerivAt_id' τ).const_add _).add
    (((gamma_rate hγ he τ).sub (mean_rate hφ τ).differentiableAt.hasDerivAt).div_const 2)

theorem spatialPower_smooth (hφ : Smooth2 φ) (hψ : Smooth2 ψ) : Smooth1 (spatialPower φ ψ) :=
  fun p hp => ((hφ.first_x p hp).pow 2).add
    ((weight_smooth hφ p hp).mul ((hψ.first_x p hp).pow 2))

theorem spatialPower_nonneg (φ ψ : Field) {p : ℝ × ℝ} (hp : 0 < p.1) :
    0 ≤ spatialPower φ ψ p := by
  have := weight_pos φ hp
  unfold spatialPower
  positivity

theorem spatialPower_zero_iff (hφ : Smooth2 φ) (hψ : Smooth2 ψ)
    (hf : Periodic φ) (hh : Periodic ψ) (ht : 0 < t) :
    circle (spatialPower φ ψ) t = 0 ↔ UniformAt φ t ∧ UniformAt ψ t := by
  have hp : Periodic (spatialPower φ ψ) := by
    intro u hu x
    simp only [spatialPower,weight,hf u hu x,hf.space hφ.regular u hu x,hh.space hψ.regular u hu x]
  have h := slice_zero (spatialPower_smooth hφ hψ) hp ht
    (fun x => spatialPower_nonneg φ ψ (p := (t,x)) ht)
  rw [mul_eq_zero,or_iff_right ht.ne'] at h
  rw [circle,h,uniform_iff hφ.regular ht,uniform_iff hψ.regular ht,← forall_and]
  refine forall_congr' fun x => ?_
  unfold spatialPower
  have hw := weight_pos φ (p := (t,x)) ht
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (mul_nonneg hw.le (sq_nonneg _)),
    mul_eq_zero,or_iff_right hw.ne',sq_eq_zero_iff,sq_eq_zero_iff]

theorem exchange_cancel (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (ht : 0 < t) :
    growth φ ψ t * t - t^2 * circle (Noether.source φ ψ) t =
      t^2 * circle (spatialPower φ ψ) t := by
  have hv : Smooth1 (Noether.source φ ψ) :=
    fun p hp => (weight_smooth hφ p hp).mul
      (((hψ.first_t p hp).pow 2).sub ((hψ.first_x p hp).pow 2))
  have hc := space_cont (production_smooth hφ hψ).cont ht
  have hd := space_cont hv.cont ht
  unfold growth circle
  rw [mul_right_comm t _ t,← sq,← mul_sub,
    ← intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hd.intervalIntegrable _ _)]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  unfold production spatialPower Noether.source
  ring

theorem logVolume_acceleration (hL : 0 < L) (hφ : Smooth2 φ) (hψ : Smooth2 ψ)
    (hγ : Smooth2 γ) (he : Equations φ ψ γ) (hf : Periodic φ) (hh : Periodic ψ)
    (τ : ℝ) :
    HasDerivAt (deriv (logVolume L φ ψ γ))
      ((exp τ)^2 * circle (spatialPower φ ψ) (exp τ) / (4*π)) τ := by
  have hw : Waves φ ψ := fun p hp => ⟨(he p hp).1,(he p hp).2.1⟩
  have hd := (E_rate hφ hψ hw hf hh (exp_pos τ)).comp τ (hasDerivAt_exp τ)
  rw [show deriv (logVolume L φ ψ γ) = _ from
    funext (fun a => (logVolume_rate hL hφ hγ he a).deriv)]
  refine ((((hd.div_const (2*π)).sub (mean_acceleration hφ hw hf τ)).div_const 2).const_add 1).congr_deriv ?_
  rw [← exchange_cancel hφ hψ (exp_pos τ)]
  ring

#print axioms logVolume
#print axioms spatialPower
#print axioms log_volume_point
#print axioms logVolume_eq
#print axioms gamma_rate
#print axioms logVolume_rate
#print axioms spatialPower_smooth
#print axioms spatialPower_nonneg
#print axioms spatialPower_zero_iff
#print axioms exchange_cancel
#print axioms logVolume_acceleration
end ADM.Gowdy.Cross.Convex

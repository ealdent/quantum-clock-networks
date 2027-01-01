import GowdyCrossADM
import GowdyCrossVacuum

/-! # Spatial log volume in the two-polarization areal chart

The average of the logarithm and the logarithm of the integral are
different observables. Both respond affinely to changing the momentum
of log length at fixed fields, even when the slice is inhomogeneous.
-/
noncomputable section
namespace ADM.Gowdy.Cross.VolumeForm
open Real Cauchy Canonical
open ArealForm (u)
open ArealReduction (piAt)
open ArealCanonical (Q P)
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

def geometric (L R : ℝ) (φ ψ γ : Field) :=
  (∫ x in 0..2*π, log (volume L φ ψ γ (R/L,x))) / (2*π)

def totalVolume (L R : ℝ) (φ ψ γ : Field) :=
  ∫ x in 0..2*π, volume L φ ψ γ (R/L,x)

def arithmetic (L R : ℝ) (φ ψ γ : Field) := log (totalVolume L R φ ψ γ)

def remainder (L R : ℝ) (φ : Field) :=
  (∫ x in 0..2*π, u φ (R/L,x) + φ (R/L,x) + φ (R/L,x)^2/4) / (4*π)

variable {ε L R m n : ℝ} {φ ψ γ δ : Field} {d j : Data}

theorem log_volume (hL : 0 < L) (hR : 0 < R) (φ ψ γ : Field) (x : ℝ) :
    log (volume L φ ψ γ (R/L,x)) =
      log R + log L / 2 + (γ (R/L,x) - φ (R/L,x)) / 2 := by
  have hp : 0 < (R/L,x).1 := div_pos hR hL
  rw [volume,log_sqrt (det_pos hL φ ψ γ hp).le,det_eq]
  change log (L * exp (γ (R/L,x) - φ (R/L,x)) * (L * (R/L))^2) / 2 = _
  rw [mul_div_cancel₀ _ hL.ne',log_mul (by positivity) (by positivity),
    log_mul hL.ne' (by positivity),log_exp,log_pow]
  push_cast
  ring

theorem log_volume_cont (hL : 0 < L) (hR : 0 < R)
    (hφ : Regular φ) (hγ : Regular γ) (ψ : Field) :
    Continuous (fun x => log (volume L φ ψ γ (R/L,x))) := by
  have hf : Continuous (fun x => φ (R/L,x)) :=
    continuous_iff_continuousAt.mpr fun x => (hφ.x (R/L,x) (div_pos hR hL)).continuousAt
  have hg : Continuous (fun x => γ (R/L,x)) :=
    continuous_iff_continuousAt.mpr fun x => (hγ.x (R/L,x) (div_pos hR hL)).continuousAt
  simp_rw [log_volume hL hR]
  exact continuous_const.add ((hg.sub hf).div_const 2)

theorem geometric_eq (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R)
    (hφ : Regular φ) (hγ : Regular γ) (ψ : Field) :
    geometric L R φ ψ γ =
      log R + log L/2 + 1 + piAt ε L φ γ R / (4*π*ε*L) - remainder L R φ := by
  have ht := div_pos hR hL
  have hn : ε ≠ 0 := fun h => by simp [h] at hε
  let A := log R + log L/2 + 1
  let B (x : ℝ) := logMomentum ε L (γ (R/L,x)) (φ (R/L,x)) (u φ (R/L,x))
  let C (x : ℝ) := u φ (R/L,x) + φ (R/L,x) + φ (R/L,x)^2/4
  have hf : Continuous (fun x => φ (R/L,x)) :=
    continuous_iff_continuousAt.mpr fun x => (hφ.x (R/L,x) ht).continuousAt
  have hv : Continuous (fun x => dt φ (R/L,x)) :=
    continuous_iff_continuousAt.mpr fun x => (hφ.xt (R/L,x) ht).continuousAt
  have hb : Continuous B := logMomentum_cont _ _ _ ht hφ hγ
  have hc : Continuous C := ((continuous_const.mul hv).add hf).add ((hf.pow 2).div_const 4)
  have he (x : ℝ) :
      log (volume L φ ψ γ (R/L,x)) = A + B x / (2*ε*L) - C x / 2 := by
    rw [log_volume hL hR]
    unfold A B C logMomentum
    field_simp
    ring
  rw [geometric,remainder,Canonical.piAt_eq]
  simp_rw [he]
  rw [intervalIntegral.integral_sub
    ((continuous_const.add (hb.div_const _)).intervalIntegrable _ _)
    ((hc.div_const _).intervalIntegrable _ _),
    intervalIntegral.integral_add (intervalIntegrable_const)
      ((hb.div_const _).intervalIntegrable _ _),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    intervalIntegral.integral_div,intervalIntegral.integral_div]
  change (2*π*A + (∫ x in 0..2*π, B x) / (2*ε*L) - (∫ x in 0..2*π, C x)/2) / (2*π) =
    A + (∫ x in 0..2*π, B x)/(4*π*ε*L) - (∫ x in 0..2*π, C x)/(4*π)
  have hp := pi_pos
  field_simp
  ring

theorem totalVolume_pos (hL : 0 < L) (hR : 0 < R) (hφ : Regular φ)
    (hγ : Regular γ) (ψ : Field) :
    0 < totalVolume L R φ ψ γ := by
  have hp (x : ℝ) : 0 < volume L φ ψ γ (R/L,x) := volume_pos hL φ ψ γ (div_pos hR hL)
  have hc := Real.continuous_exp.comp (log_volume_cont hL hR hφ hγ ψ)
  simp only [Function.comp_def] at hc
  simp_rw [fun x => exp_log (hp x)] at hc
  exact intervalIntegral.integral_pos (by positivity) hc.continuousOn (fun x _ => (hp x).le)
    ⟨0,⟨le_rfl,by positivity⟩,hp 0⟩


theorem log_volume_shift {S : ℝ} (h : Completion L φ ψ γ) (h' : Completion L φ ψ δ)
    (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) (hS : 0 < S)
    (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (x : ℝ) :
    log (volume L φ ψ γ (S/L,x)) = log (volume L φ ψ δ (S/L,x)) +
      (piAt ε L φ γ R - piAt ε L φ δ R) / (4*π*ε*L) := by
  have hn : ε ≠ 0 := fun e => by simp [e] at hε
  have hp := pi_pos
  rw [log_volume hL hS,log_volume hL hS,h.pi_difference h' hL hR hφ hψ ε,
    ← h.difference h' hL hφ hψ (div_pos hR hL) (S/L,x) (div_pos hS hL)]
  field_simp
  ring

theorem totalVolume_shift {S : ℝ} (h : Completion L φ ψ γ) (h' : Completion L φ ψ δ)
    (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) (hS : 0 < S)
    (hφ : Smooth2 φ) (hψ : Smooth2 ψ) :
    totalVolume L S φ ψ γ =
      exp ((piAt ε L φ γ R - piAt ε L φ δ R) / (4*π*ε*L)) * totalVolume L S φ ψ δ := by
  rw [totalVolume,totalVolume,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [← exp_log (volume_pos hL φ ψ γ (p := (S/L,x)) (div_pos hS hL)),
    log_volume_shift h h' hε hL hR hS hφ hψ,add_comm,exp_add,
    exp_log (volume_pos hL φ ψ δ (div_pos hS hL))]

theorem arithmetic_shift {S : ℝ} (h : Completion L φ ψ γ) (h' : Completion L φ ψ δ)
    (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) (hS : 0 < S)
    (hφ : Smooth2 φ) (hψ : Smooth2 ψ) :
    arithmetic L S φ ψ γ = arithmetic L S φ ψ δ +
      (piAt ε L φ γ R - piAt ε L φ δ R) / (4*π*ε*L) := by
  rw [arithmetic,arithmetic,totalVolume_shift h h' hε hL hR hS hφ hψ,
    log_mul (exp_pos _).ne' (totalVolume_pos hL hS hφ.regular h'.smooth.regular ψ).ne',
    log_exp,add_comm]

theorem geometric_shift {S : ℝ} (h : Completion L φ ψ γ) (h' : Completion L φ ψ δ)
    (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) (hS : 0 < S)
    (hφ : Smooth2 φ) (hψ : Smooth2 ψ) :
    geometric L S φ ψ γ = geometric L S φ ψ δ +
      (piAt ε L φ γ R - piAt ε L φ δ R) / (4*π*ε*L) := by
  have hc := log_volume_cont hL hS hφ.regular h'.smooth.regular ψ
  have hp := pi_pos
  rw [geometric,geometric]
  simp_rw [log_volume_shift h h' hε hL hR hS hφ hψ]
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,add_div]
  congr 1
  exact mul_div_cancel_left₀ _ (by positivity)

#print axioms geometric
#print axioms totalVolume
#print axioms arithmetic
#print axioms remainder
#print axioms log_volume
#print axioms log_volume_cont
#print axioms geometric_eq
#print axioms totalVolume_pos
#print axioms log_volume_shift
#print axioms totalVolume_shift
#print axioms arithmetic_shift
#print axioms geometric_shift

end ADM.Gowdy.Cross.VolumeForm

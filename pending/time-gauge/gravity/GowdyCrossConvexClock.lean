import GowdyCrossConvexSlope

/-! # Lower bound for the geometric mean clock

The logarithmic slope is at least three quarters. If this bound is
attained, the entire clock is affine with that slope. This uses the
constraint on γ and both polarizations of the metric.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Convex
open Real Canonical
open Noether (circle logMean)
set_option maxHeartbeats 1100000
set_option maxRecDepth 2800

def excess (φ ψ : Field) (p : ℝ × ℝ) :=
  1 + 2 * (up (density φ ψ) p - Noether.momentum φ p)

variable {φ ψ γ : Field} {L t : ℝ} {p : ℝ × ℝ}

theorem excess_eq (φ ψ : Field) (p : ℝ × ℝ) :
    excess φ ψ p = (p.1 * dt φ p - 1)^2 + (p.1 * dx φ p)^2 +
      weight φ p * ((p.1 * dt ψ p)^2 + (p.1 * dx ψ p)^2) := by
  unfold excess up density Noether.momentum Gowdy.energy
  ring

theorem excess_nonneg (φ ψ : Field) (hp : 0 < p.1) : 0 ≤ excess φ ψ p := by
  have := weight_pos φ hp
  rw [excess_eq]
  positivity

theorem excess_zero_iff (φ ψ : Field) (hp : 0 < p.1) :
    excess φ ψ p = 0 ↔ p.1 * dt φ p = 1 ∧ dx φ p = 0 ∧ dt ψ p = 0 ∧ dx ψ p = 0 := by
  have hw := weight_pos φ hp
  rw [excess_eq,add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    mul_eq_zero,or_iff_right hw.ne',add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp only [sq_eq_zero_iff,sub_eq_zero,mul_eq_zero,or_iff_right hp.ne',and_assoc]

theorem excess_smooth (hφ : Smooth2 φ) (hψ : Smooth2 ψ) : Smooth1 (excess φ ψ) :=
  fun p hp => contDiffAt_const.add (contDiffAt_const.mul
    (((density_smooth hφ hψ).upward p hp).sub (Noether.momentum_smooth hφ p hp)))

theorem excess_periodic (hφ : Regular φ) (hψ : Regular ψ)
    (hf : Periodic φ) (hh : Periodic ψ) : Periodic (excess φ ψ) := by
  intro u hu x
  simp only [excess,(density_periodic hφ hψ hf hh).upward u hu x,
    Noether.momentum,hf.time u hu x]

theorem slope_eq (hL : 0 < L) (hφ : Smooth2 φ) (hψ : Smooth2 ψ)
    (hγ : Smooth2 γ) (he : Equations φ ψ γ) (τ : ℝ) :
    deriv (logVolume L φ ψ γ) τ = 3/4 + circle (excess φ ψ) (exp τ) / (8*π) := by
  have hc := space_cont (density_smooth hφ hψ).upward.cont (exp_pos τ)
  have hm := space_cont (Noether.momentum_smooth hφ).cont (exp_pos τ)
  have hp := pi_pos
  rw [(logVolume_rate hL hφ hγ he τ).deriv,(Noether.mean_rate hφ τ).deriv]
  unfold circle excess
  rw [intervalIntegral.integral_add intervalIntegrable_const
      ((continuous_const.mul (hc.sub hm)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hm.intervalIntegrable _ _),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  simp only [E_total,total,zero_add]
  field_simp
  ring

theorem clock (hL : 0 < L) (hφ : Smooth2 φ) (hψ : Smooth2 ψ)
    (hγ : Smooth2 γ) (he : Equations φ ψ γ) (τ : ℝ) :
    3/4 ≤ deriv (logVolume L φ ψ γ) τ := by
  rw [slope_eq hL hφ hψ hγ he τ]
  exact le_add_of_nonneg_right (div_nonneg (intervalIntegral.integral_nonneg
    (by positivity) (fun x _ => excess_nonneg φ ψ (p := (exp τ,x)) (exp_pos τ))) (by positivity))

theorem minimal_iff (hL : 0 < L) (hφ : Smooth2 φ) (hψ : Smooth2 ψ)
    (hγ : Smooth2 γ) (he : Equations φ ψ γ) (hf : Periodic φ) (hh : Periodic ψ) (τ : ℝ) :
    deriv (logVolume L φ ψ γ) τ = 3/4 ↔
    ∀ x, exp τ * dt φ (exp τ,x) = 1 ∧ dx φ (exp τ,x) = 0 ∧
      dt ψ (exp τ,x) = 0 ∧ dx ψ (exp τ,x) = 0 := by
  have ht := exp_pos τ
  have hz := slice_zero (excess_smooth hφ hψ) (excess_periodic hφ.regular hψ.regular hf hh)
    ht (fun x => excess_nonneg φ ψ (p := (exp τ,x)) ht)
  rw [mul_eq_zero,or_iff_right ht.ne'] at hz
  rw [slope_eq hL hφ hψ hγ he τ,add_eq_left,div_eq_zero_iff,or_iff_left (by positivity),circle,hz]
  exact forall_congr' fun x => excess_zero_iff φ ψ (p := (exp τ,x)) ht

theorem minimal_global (hL : 0 < L) (hφ : Smooth2 φ) (hψ : Smooth2 ψ)
    (hγ : Smooth2 γ) (he : Equations φ ψ γ) (hf : Periodic φ) (hh : Periodic ψ) {τ : ℝ}
    (hz : deriv (logVolume L φ ψ γ) τ = 3/4) :
    Homogeneous φ ψ ∧ ∀ u, deriv (logVolume L φ ψ γ) u = 3/4 := by
  have ht := exp_pos τ
  have h := (minimal_iff hL hφ hψ hγ he hf hh τ).mp hz
  have hw : Waves φ ψ := fun p hp => ⟨(he p hp).1,(he p hp).2.1⟩
  have hu := homogeneous_of_slice hφ hψ hw hf hh ht
    ((uniform_iff hφ.regular ht).mpr fun x => (h x).2.1)
    ((uniform_iff hψ.regular ht).mpr fun x => (h x).2.2.2)
    (fun x => mul_left_cancel₀ ht.ne' ((h x).1.trans (h 0).1.symm))
    (fun x => (h x).2.2.1.trans (h 0).2.2.1.symm)
  exact ⟨hu,fun u => (slope_constant hL hφ hψ hγ he hf hh hu u τ).trans hz⟩

#print axioms excess
#print axioms excess_eq
#print axioms excess_nonneg
#print axioms excess_zero_iff
#print axioms excess_smooth
#print axioms excess_periodic
#print axioms slope_eq
#print axioms clock
#print axioms minimal_iff
#print axioms minimal_global
end ADM.Gowdy.Cross.Convex

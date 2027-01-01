import GowdyCrossVolumeDensity

/-! # The integrated spatial volume

V is the volume per unit coordinate area of the two Killing directions.
Its logarithmic derivative is the volume-weighted mean of the pointwise
rates. The argument uses the constraint without spatial boundary terms. -/

noncomputable section
namespace ADM.Gowdy.Cross.Volume
open Real Filter Set
open scoped Topology
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 3000

variable {L s t : ℝ} {p : ℝ × ℝ} {φ ψ γ : Field}

def V (L : ℝ) (φ γ : Field) (t : ℝ) :=
  ∫ x in 0..2*π, rho L φ γ (t,x)

def G (L : ℝ) (φ γ : Field) (τ : ℝ) := log (V L φ γ (exp τ))

theorem V_volume (hL : 0 < L) (φ ψ γ : Field) (ht : 0 < t) :
    V L φ γ t = ∫ x in 0..2*π, Canonical.volume L φ ψ γ (t,x) :=
  intervalIntegral.integral_congr fun x _ => rho_volume hL φ ψ γ (p := (t,x)) ht

theorem V_pos (hL : 0 < L) (hφ : Smooth2 φ) (hγ : Smooth2 γ) (ht : 0 < t) :
    0 < V L φ γ t := by
  have hr (x : ℝ) : 0 < rho L φ γ (t,x) := rho_pos hL φ γ ht
  exact intervalIntegral.integral_pos two_pi_pos
    (space_cont (rho_smooth L hφ hγ).cont ht).continuousOn
    (fun x _ => (hr x).le) ⟨0,left_mem_Icc.mpr two_pi_pos.le,hr 0⟩

theorem V_deriv (L : ℝ) (hφ : Smooth2 φ) (hγ : Smooth2 γ) (ht : 0 < t) :
    HasDerivAt (V L φ γ) (∫ x in 0..2*π, dt (rho L φ γ) (t,x)) t := by
  simpa only [V,total,zero_add] using ArealReduction.total_rate (rho_smooth L hφ hγ) ht

theorem V_rate (L : ℝ) (hφ : Smooth2 φ) (hγ : Smooth2 γ)
    (h : Equations φ ψ γ) (ht : 0 < t) :
    deriv (V L φ γ) t * t = ∫ x in 0..2*π, rho L φ γ (t,x) * rate φ ψ (t,x) := by
  rw [(V_deriv L hφ hγ ht).deriv,← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_congr fun x _ => rho_rate L hφ hγ h (p := (t,x)) ht

theorem V_lower (hL : 0 < L) (hφ : Smooth2 φ) (hγ : Smooth2 γ)
    (h : Equations φ ψ γ) (ht : 0 < t) : 3/4 * V L φ γ t ≤ deriv (V L φ γ) t * t := by
  rw [V,(V_deriv L hφ hγ ht).deriv,← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_const_mul]
  have hs := rho_smooth L hφ hγ
  refine intervalIntegral.integral_mono_on two_pi_pos.le
    ((continuous_const.mul (space_cont hs.cont ht)).intervalIntegrable _ _)
    (((space_cont hs.dt_cont ht).mul continuous_const).intervalIntegrable _ _) ?_
  intro x _
  rw [rho_rate L hφ hγ h (p := (t,x)) ht,mul_comm (3/4)]
  exact mul_le_mul_of_nonneg_left (rate_lower _ _ _) (rho_pos hL φ γ ht).le

theorem G_deriv (hL : 0 < L) (hφ : Smooth2 φ) (hγ : Smooth2 γ) (τ : ℝ) :
    HasDerivAt (G L φ γ)
      (deriv (V L φ γ) (exp τ) * exp τ / V L φ γ (exp τ)) τ := by
  have ht := ((V_deriv L hφ hγ (exp_pos τ)).differentiableAt.hasDerivAt).comp τ
    (Real.hasDerivAt_exp τ)
  exact ht.log (V_pos hL hφ hγ (exp_pos τ)).ne'

theorem G_rate (hL : 0 < L) (hφ : Smooth2 φ) (hγ : Smooth2 γ)
    (h : Equations φ ψ γ) (τ : ℝ) :
    deriv (G L φ γ) τ =
      (∫ x in 0..2*π, rho L φ γ (exp τ,x) * rate φ ψ (exp τ,x)) / V L φ γ (exp τ) := by
  rw [(G_deriv hL hφ hγ τ).deriv,V_rate L hφ hγ h (exp_pos τ)]

theorem clock (hL : 0 < L) (hφ : Smooth2 φ) (hγ : Smooth2 γ)
    (h : Equations φ ψ γ) : Clock (G L φ γ) := by
  intro τ
  rw [(G_deriv hL hφ hγ τ).deriv,le_div_iff₀ (V_pos hL hφ hγ (exp_pos τ))]
  exact V_lower hL hφ hγ h (exp_pos τ)

#print axioms V
#print axioms G
#print axioms V_volume
#print axioms V_pos
#print axioms V_deriv
#print axioms V_rate
#print axioms V_lower
#print axioms G_deriv
#print axioms G_rate
#print axioms clock

end ADM.Gowdy.Cross.Volume

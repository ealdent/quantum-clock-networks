import GowdyCrossNoetherCharge

/-! # The spatial mean in logarithmic time

The mean evolves with the sum of the conserved dilation charge and a
time-dependent exchange term. Its acceleration is a signed difference
of the two weighted second-polarization energies.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Noether
open Real Canonical Filter
open scoped Topology
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

def logMean (φ : Field) (τ : ℝ) := circle φ (exp τ) / (2*π)

def FreeMean (φ : Field) : Prop := ∃ q p : ℝ, ∀ τ : ℝ, logMean φ τ = q + τ*p

variable {φ ψ : Field} {s t : ℝ}

theorem mean_rate (hφ : Smooth2 φ) (τ : ℝ) :
    HasDerivAt (logMean φ) (circle (momentum φ) (exp τ) / (2*π)) τ := by
  have hd := (circle_rate (scalar_smooth hφ) (exp_pos τ)).comp τ (hasDerivAt_exp τ)
  refine (hd.div_const (2*π)).congr_deriv ?_
  rw [circle,circle,← intervalIntegral.integral_mul_const]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  exact mul_comm _ _

theorem mean_velocity (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hw : Waves φ ψ)
    (hf : Periodic φ) (hh : Periodic ψ) (hs : 0 < s) (τ : ℝ) :
    deriv (logMean φ) τ = (N φ ψ s + transfer φ ψ (exp τ)) / (2*π) := by
  rw [(mean_rate hφ τ).deriv,momentum_eq hφ hψ (exp_pos τ),
    N_conserved hφ hψ hw hf hh hs (exp_pos τ)]

theorem mean_change (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hw : Waves φ ψ)
    (hf : Periodic φ) (hh : Periodic ψ) (hs : 0 < s) (a b : ℝ) :
    logMean φ b - logMean φ a =
      ((b-a)*N φ ψ s + ∫ τ in a..b, transfer φ ψ (exp τ)) / (2*π) := by
  have hc : Continuous (fun τ => transfer φ ψ (exp τ)) :=
    continuous_iff_continuousAt.mpr fun τ =>
      (circle_cont (exchange_smooth hφ hψ) (exp_pos τ)).comp (continuous_exp.continuousAt)
  have hd (τ : ℝ) : HasDerivAt (logMean φ) ((N φ ψ s + transfer φ ψ (exp τ)) / (2*π)) τ := by
    rw [← mean_velocity hφ hψ hw hf hh hs τ]
    exact (mean_rate hφ τ).differentiableAt.hasDerivAt
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (f := logMean φ)
    (fun τ _ => hd τ) (((continuous_const.add hc).div_const _).intervalIntegrable _ _),
    intervalIntegral.integral_div,intervalIntegral.integral_add intervalIntegrable_const
      (hc.intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul]

theorem mean_acceleration (hφ : Smooth2 φ) (hw : Waves φ ψ)
    (hf : Periodic φ) (τ : ℝ) :
    HasDerivAt (deriv (logMean φ))
      ((exp τ)^2 * circle (source φ ψ) (exp τ) / (2*π)) τ := by
  rw [show deriv (logMean φ) = _ from funext (fun a => (mean_rate hφ a).deriv)]
  have hd := (momentum_rate hφ hw hf (exp_pos τ)).comp τ (hasDerivAt_exp τ)
  refine (hd.div_const (2*π)).congr_deriv ?_
  ring

theorem acceleration_eq (hφ : Smooth2 φ) (hw : Waves φ ψ)
    (hf : Periodic φ) (ht : 0 < t) :
    deriv (deriv (logMean φ)) (log t) =
      t^2 * (∫ x in 0..2*π, weight φ (t,x) * (dt ψ (t,x)^2 - dx ψ (t,x)^2)) / (2*π) := by
  rw [(mean_acceleration hφ hw hf (log t)).deriv,exp_log ht]
  rfl

private theorem affine_deriv (q p : ℝ) :
    deriv (fun τ : ℝ => q + τ*p) = fun _ => p := by
  funext τ
  simpa only [one_mul] using (((hasDerivAt_id' τ).mul_const p).const_add q).deriv

theorem no_affine_at {τ : ℝ} (h : deriv (deriv (logMean φ)) τ ≠ 0) (q p : ℝ) :
    ¬(logMean φ =ᶠ[𝓝 τ] fun b => q + b*p) := by
  intro he
  apply h
  rw [he.deriv.deriv_eq,affine_deriv]
  exact (hasDerivAt_const τ p).deriv

theorem free_iff (hφ : Smooth2 φ) (hw : Waves φ ψ) (hf : Periodic φ) :
    FreeMean φ ↔ ∀ t : ℝ, 0 < t → circle (source φ ψ) t = 0 := by
  constructor
  · rintro ⟨q,p,hq⟩ t ht
    have ha := (mean_acceleration hφ hw hf (log t)).deriv
    rw [exp_log ht,funext hq,affine_deriv,(hasDerivAt_const (log t) p).deriv,eq_comm] at ha
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp ha).resolve_right (by positivity))).resolve_left
      (by positivity)
  · intro hz
    have hd (τ : ℝ) : HasDerivAt (deriv (logMean φ)) 0 τ := by
      simpa only [hz _ (exp_pos τ),mul_zero,zero_div] using mean_acceleration hφ hw hf τ
    let p := deriv (logMean φ) 0
    have hv (τ : ℝ) : deriv (logMean φ) τ = p :=
      is_const_of_deriv_eq_zero (fun a => (hd a).differentiableAt)
        (fun a => (hd a).deriv) τ 0
    have he (τ : ℝ) : HasDerivAt (fun a => logMean φ a - a*p) 0 τ := by
      refine ((mean_rate hφ τ).differentiableAt.hasDerivAt.sub
        ((hasDerivAt_id' τ).mul_const p)).congr_deriv ?_
      rw [hv τ,one_mul,sub_self]
    refine ⟨logMean φ 0,p,fun τ => ?_⟩
    have heq := is_const_of_deriv_eq_zero (fun a => (he a).differentiableAt)
      (fun a => (he a).deriv) τ 0
    simpa only [zero_mul,sub_zero] using sub_eq_iff_eq_add.mp heq

#print axioms logMean
#print axioms FreeMean
#print axioms mean_rate
#print axioms mean_velocity
#print axioms mean_change
#print axioms mean_acceleration
#print axioms acceleration_eq
#print axioms no_affine_at
#print axioms free_iff
end ADM.Gowdy.Cross.Noether

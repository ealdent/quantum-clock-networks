import GowdyCrossNoetherMean

/-! # A sufficient condition for a turning mean clock

A slice at rest in the second polarization with genuine spatial variation
has strictly negative mean acceleration. At a simultaneous critical point
of the mean this produces equal readings on opposite sides in every
neighborhood, at different physical areas.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Noether
open Real Canonical Set Filter
open scoped Topology
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

variable {φ ψ : Field} {t τ δ : ℝ}

theorem acceleration_negative (hφ : Smooth2 φ) (hψ : Smooth2 ψ)
    (hw : Waves φ ψ) (hf : Periodic φ) (ht : 0 < t)
    (hle : ∀ x ∈ Icc 0 (2*π), dt ψ (t,x)^2 ≤ dx ψ (t,x)^2)
    (hlt : ∃ x ∈ Icc 0 (2*π), dt ψ (t,x)^2 < dx ψ (t,x)^2) :
    deriv (deriv (logMean φ)) (log t) < 0 := by
  have hi : circle (source φ ψ) t < 0 := by
    obtain ⟨x,hx,h₁⟩ := hlt
    have hv := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (g := fun _ => (0:ℝ)) (by positivity : (0:ℝ) < 2*π)
      (space_cont (source_smooth hφ hψ).cont ht).continuousOn continuousOn_const
      (fun y hy => mul_nonpos_of_nonneg_of_nonpos
        (weight_pos φ (p := (t,y)) ht).le (sub_nonpos.mpr (hle y ⟨hy.1.le,hy.2⟩)))
      ⟨x,hx,mul_neg_of_pos_of_neg (weight_pos φ (p := (t,x)) ht)
        (sub_neg.mpr h₁)⟩
    simpa only [circle,intervalIntegral.integral_zero] using hv
  rw [(mean_acceleration hφ hw hf _).deriv,exp_log ht]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hi) (by positivity)

theorem at_rest (hφ : Smooth2 φ) (hψ : Smooth2 ψ)
    (hw : Waves φ ψ) (hf : Periodic φ) (ht : 0 < t)
    (hz : ∀ x, dt ψ (t,x) = 0) (hx : ∃ x ∈ Icc 0 (2*π), dx ψ (t,x) ≠ 0) :
    deriv (deriv (logMean φ)) (log t) < 0 := by
  obtain ⟨x,hx,hn⟩ := hx
  refine acceleration_negative hφ hψ hw hf ht (fun y _ => ?_) ⟨x,hx,?_⟩
  · rw [hz,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  · rw [hz,zero_pow (by decide : 2 ≠ 0)]
    exact sq_pos_of_ne_zero hn

/-- Two equal readings below the critical value, as close to τ as requested. -/
def Repeats (f : ℝ → ℝ) (τ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ a ∈ Ioo (τ-δ) τ, ∃ b ∈ Ioo τ (τ+δ), f a = f b ∧ f a < f τ

private theorem turn {f : ℝ → ℝ} {v : ℝ} (hf : Differentiable ℝ f)
    (hz : deriv f τ = 0) (hd : HasDerivAt (deriv f) v τ) (hv : v < 0) :
    Repeats f τ := by
  intro δ hδ
  have h : ∀ᶠ x in 𝓝[≠] τ, slope (deriv f) τ x < 0 :=
    (hasDerivAt_iff_tendsto_slope.mp hd).eventually (gt_mem_nhds hv)
  obtain ⟨ρ,hρ,hsl⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  let d := min δ ρ / 2
  have hd₀ : 0 < d := half_pos (lt_min hδ hρ)
  have h₁ : d < ρ := (half_lt_self (lt_min hδ hρ)).trans_le (min_le_right _ _)
  have h₂ : d < δ := (half_lt_self (lt_min hδ hρ)).trans_le (min_le_left _ _)
  have hl : τ-d < τ := by linarith
  have hr : τ < τ+d := by linarith
  have hleft : f (τ-d) < f τ := by
    obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope' f hl hf.continuous.continuousOn hf.differentiableOn
    have he' := hsl (y := x) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hx.1,hx.2])
      (show x ∈ ({τ} : Set ℝ)ᶜ from hx.2.ne)
    rw [slope_comm,slope_neg_iff_of_le hx.2.le,hz,he] at he'
    exact (slope_pos_iff_of_le hl.le).mp he'
  have hright : f (τ+d) < f τ := by
    obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope' f hr hf.continuous.continuousOn hf.differentiableOn
    have he' := hsl (y := x) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hx.1,hx.2])
      (show x ∈ ({τ} : Set ℝ)ᶜ from hx.1.ne')
    rw [slope_neg_iff_of_le hx.1.le,hz,he] at he'
    exact (slope_neg_iff_of_le hr.le).mp he'
  let z := max (f (τ-d)) (f (τ+d))
  have hz' : z < f τ := max_lt hleft hright
  obtain ⟨a,ha,ea⟩ := intermediate_value_Icc hl.le hf.continuous.continuousOn
    (show z ∈ Icc (f (τ-d)) (f τ) from ⟨le_max_left _ _,hz'.le⟩)
  obtain ⟨b,hb,eb⟩ := intermediate_value_Icc' hr.le hf.continuous.continuousOn
    (show z ∈ Icc (f (τ+d)) (f τ) from ⟨le_max_right _ _,hz'.le⟩)
  have ha' : a ≠ τ := fun e => hz'.ne (ea.symm.trans (congrArg f e))
  have hb' : b ≠ τ := fun e => hz'.ne (eb.symm.trans (congrArg f e))
  exact ⟨a,⟨by linarith [ha.1],lt_of_le_of_ne ha.2 ha'⟩,
    b,⟨lt_of_le_of_ne hb.1 hb'.symm,by linarith [hb.2]⟩,ea.trans eb.symm,ea.trans_lt hz'⟩

theorem repeated_readings (hφ : Smooth2 φ) (hw : Waves φ ψ) (hf : Periodic φ)
    (hz : deriv (logMean φ) τ = 0) (ha : deriv (deriv (logMean φ)) τ < 0) :
    Repeats (logMean φ) τ :=
  turn (fun b => (mean_rate hφ b).differentiableAt) hz
    (mean_acceleration hφ hw hf τ).differentiableAt.hasDerivAt ha

#print axioms acceleration_negative
#print axioms at_rest
#print axioms Repeats
#print axioms repeated_readings
end ADM.Gowdy.Cross.Noether

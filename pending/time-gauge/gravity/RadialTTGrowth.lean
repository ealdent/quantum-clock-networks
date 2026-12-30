import RadialTTMinimum
import RadialTTAutomatic

/-! # Finite action beyond one cutoff excludes the entire growing mode -/
noncomputable section
namespace ADM.Quantum.HJ.RadialTT
open Filter Set
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 950000

variable {k r a b : ℝ}

open Flow
variable {c : ℝ} {F : ℂ → ℂ}

variable {f : ℝ → ℝ} {L : ℝ}

theorem Solves.smooth (h : Solves k f) : Smooth f :=
  ⟨h.vel,fun r hr => (h.acc r hr).continuousAt⟩

theorem trace_bound (hk : 0 < k) (ha : 0 < a) (h : Smooth f)
    (hl : Tendsto (action k a f) atTop (𝓝 L)) (har : a ≤ r) (hr : 1 ≤ r) :
    |f r/r| ≤ Real.sqrt ((1+k)*L/k^2) := by
  have hp := ha.trans_le har
  have cost := cost_le hk ha h hl hp
  have u : action k a f a = 0 := by simp [action]
  have e : action k a f a ≤ action k a f r := action_mono ha h k ha hp har
  rw [u] at e
  have eq : k^2/(1+k) * (f r/r)^2 ≤ boundary k f r := by
    rw [boundary,coefficient]
    field_simp
    nlinarith [mul_nonneg (sq_nonneg (f r)) (sub_nonneg.mpr hr)]
  have bound : k^2/(1+k) * (f r/r)^2 ≤ L :=
    eq.trans ((le_add_of_nonneg_left e).trans cost)
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  field_simp at bound ⊢
  linarith

theorem regular_of_action (hk : 0 < k) (ha : 0 < a) (h : Smooth f)
    (hl : Tendsto (action k a f) atTop (𝓝 L)) : Regular k f := by
  have e := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop hk)).const_mul (Real.sqrt ((1+k)*L/k^2))
  rw [mul_zero] at e
  unfold Regular
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ e
  filter_upwards [eventually_ge_atTop a,eventually_ge_atTop (1:ℝ)] with r hr h1
  rw [show f r * Real.exp (-k*r) / r = f r / r * Real.exp (-(k*r)) by
        rw [neg_mul]; ring,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (trace_bound hk ha h hl hr h1) (Real.exp_pos _).le

theorem energy_of_profile (hk : 0 < k) (ha : 0 < a) (b : ℝ) :
    Tendsto (action k a (fun r => b*U k r)) atTop (𝓝 (coefficient k a*(b*U k a)^2)) := by
  have t := attained hk ha (b*U k a)
  have e : solution k a (b*U k a) = fun r => b*U k r := by
    funext r
    rw [solution,mul_div_cancel_right₀ _ (U_pos hk ha).ne']
  rwa [e] at t

#print axioms trace_bound
#print axioms regular_of_action
#print axioms energy_of_profile

end ADM.Quantum.HJ.RadialTT

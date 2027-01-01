import SliceSignalRate
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The endpoint clip is visible in operator norm at every translation -/
noncomputable section
namespace ADM.Slice.Signal
open Filter Set Pair
open scoped Topology InnerProductSpace
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Homogeneous (reading signal scaleSquared scale_exact reading_exact
  initialSpeed line_eq spatial_eq)
open Quantum.Motion (Launch)
open Quantum.Motion.Readout (pointer speed speed_pos)
open Quantum.TorusModuli (basis matrix)
open TorusSpace (R eval avg avg_one)
open Fiber (clipped clipped_eq clipped_mem covSignal cov_cont cov_bound segment_field segment_block)
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1600000

variable {s c a T ε p r t : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State}

open Shift (H realSymbol translated multiplier)
open scoped BoundedContinuousFunction

private theorem bend_lower (f : ℝ → ℝ) (hf : Continuous f)
    (hb : ∃ C : ℝ, ∀ r, |f r| ≤ C) (η r t v : ℝ) :
    |(f (η+r) - f (η+t)) - (f (η+t) - f (η+v))| ≤
      ‖(Shift.view r f hf hb - Shift.view t f hf hb) -
        (Shift.view t f hf hb - Shift.view v f hf hb)‖ := by
  let F := realSymbol f hf hb
  have he := ((translated r F - translated t F) -
    (translated t F - translated v F)).norm_coe_le_norm η
  simp only [Shift.view_multiplier,← map_sub, Shift.multiplier_norm]
  simpa only [F,BoundedContinuousFunction.sub_apply,Shift.translated_apply,
    Shift.realSymbol_apply,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using he

/-- The scalar comparison is at the end of the history window. Its
location on the multiplication line is T-t for every observation time t. -/
theorem bend (q : Launch u a j p T ε γ) (t : ℝ) {z : ℝ} (hz : 0 < z) (hzT : z ≤ T) :
    Quantum.Motion.Readout.speed u a j p * z ≤
      ‖(display q (t+z) - display q t) - (display q t - display q (t-z))‖ := by
  have hs : |T| ≤ T := (abs_of_pos q.duration).le
  have hm : |T-z| ≤ T := by rw [abs_of_nonneg (sub_nonneg.mpr hzT)]; linarith only [hz]
  have h := value_rate q hm hs (sub_le_self _ hz.le)
  rw [sub_sub_cancel] at h
  have h₁ : value u a T γ j (T+z) = value u a T γ j T := by
    rw [value,value,clipped_eq hs,clipped,min_eq_left (le_add_of_nonneg_right hz.le),
      max_eq_right (neg_le_self q.segment.time)]
  have h₂ := bend_lower _ (value_cont q) (value_bound q) (T-t) (t+z) t (t-z)
  rw [show T-t+(t+z) = T+z by ring,sub_add_cancel,show T-t+(t-z) = T-z by ring,
    h₁,sub_self,zero_sub,abs_neg] at h₂
  exact h.trans ((le_abs_self _).trans h₂)

/-- The calibrated meter is Lipschitz but nowhere operator-norm
differentiable. This statement concerns the endpoint-clipped continuation. -/
theorem display_not_differentiable (q : Launch u a j p T ε γ) (t : ℝ) :
    ¬ DifferentiableAt ℝ (display q) t := by
  intro hd
  let B := fun z : ℝ => (display q (t+z) - display q t) - (display q t - display q (t-z))
  have h₁ := hd.hasDerivAt.scomp_of_eq 0 ((hasDerivAt_id' 0).const_add t) (by simp)
  have h₂ := hd.hasDerivAt.scomp_of_eq 0 ((hasDerivAt_id' 0).const_sub t) (by simp)
  have h : HasDerivAt B 0 0 := by
    simpa only [one_smul,neg_smul,neg_neg,sub_self,Function.comp_def,B] using
      (h₁.sub_const (display q t)).sub (h₂.const_sub (display q t))
  have hb : B 0 = 0 := by simp [B]
  have hv := h.tendsto_slope_zero_right.norm
  rw [norm_zero] at hv
  have hx : Quantum.Motion.Readout.speed u a j p ≤ 0 := by
    apply ge_of_tendsto hv
    filter_upwards [Ioc_mem_nhdsGT q.duration] with z hz
    rw [zero_add,hb,sub_zero,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hz.1,
      le_inv_mul_iff₀ hz.1,mul_comm]
    exact bend q t hz.1 hz.2
  exact (speed_pos (radius_pos q) q.clock).not_ge hx

/-- No norm-continuous bounded Hamiltonian path with a fixed observable
can reproduce the translated display even locally, on this same Hilbert space. -/
theorem no_bounded_view (q : Launch u a j p T ε γ)
    (A : Quantum.TorusUnitary.Path H) (h : ℝ) (Y : Op H) (t : ℝ) :
    ¬ display q =ᶠ[𝓝 t] Slice.view A h Y :=
  fun he => display_not_differentiable q t
    ((Slice.view_deriv A h Y t).congr_of_eventuallyEq he).differentiableAt

#print axioms bend
#print axioms display_not_differentiable
#print axioms no_bounded_view

end ADM.Slice.Signal

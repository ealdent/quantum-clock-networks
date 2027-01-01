import ConeWKBControl
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Exhaustion by compact terminal intervals

No compact support or global solution integrability is assumed. The
uniform bound on the terminal integrals proves integrability first. -/
noncomputable section
namespace ADM.Cone.Volume.WKB
open Set MeasureTheory Filter
open scoped Interval Topology
set_option maxHeartbeats 950000

variable {c k T M V : ℝ} {f : Field} {J K : ℝ → ℝ}

theorem Envelope.error_continuous (h : Envelope c k T f) (hm : 0 < M) (hV : 1 ≤ V) :
    Continuous (error M c k f V) := by
  have he : error M c k f V = fun x => difference M c k f (V,x) :=
    funext fun x => (difference_eq M c k f hV x).symm
  rw [he]
  exact (h.difference_c2 hm).continuous.comp (continuous_const.prodMk continuous_id)

theorem exhaust {u : ℝ → ℝ} {m C : ℝ} (hu : Continuous u)
    (hn : ∀ x, 0 ≤ u x) (hm : 0 < m)
    (hb : ∀ R : ℝ, 0 ≤ R → m * (∫ x in -R..R, u x) ≤ C) :
    Integrable u ∧ m * (∫ x, u x) ≤ C := by
  have ha : Tendsto (fun R : ℝ => -R) atTop atBot := tendsto_neg_atTop_atBot
  have ht : Tendsto (fun R : ℝ => R) atTop atTop := tendsto_id
  have hi : Integrable u := by
    apply integrable_of_intervalIntegral_norm_bounded (C/m) (fun _ => hu.integrableOn_Ioc) ha ht
    filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
    simp only [Real.norm_eq_abs, abs_of_nonneg (hn _)]
    exact (le_div_iff₀' hm).mpr (hb R hR)
  refine ⟨hi, le_of_tendsto
    ((intervalIntegral_tendsto_integral hi ha ht).const_mul m) ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  exact hb R hR

theorem Envelope.integral_bound (h : Envelope c k T f) (b : Bounds T f J K)
    (hm : 0 < M) (hc : c ≠ 0) (hV : V ∈ Icc 1 T) :
    Integrable (fun x => ‖error M c k f V x‖^2) ∧
      (M*c)^2 * (∫ x, ‖error M c k f V x‖^2) ≤ budget T J K := by
  refine exhaust ((h.error_continuous hm hV.1).norm.pow 2) (fun _ => sq_nonneg _)
    (sq_pos_of_ne_zero (mul_ne_zero hm.ne' hc)) ?_
  intro R hR
  simpa only [zero_sub,zero_add] using h.local_bound b hm hc hV 0 hR

def constant (c T : ℝ) (J K : ℝ → ℝ) := Real.sqrt (budget T J K) / |c|

theorem Envelope.sqrt_bound (h : Envelope c k T f) (b : Bounds T f J K)
    (hm : 0 < M) (hc : c ≠ 0) (hV : V ∈ Icc 1 T) :
    Real.sqrt (∫ x, ‖error M c k f V x‖^2) ≤ constant c T J K / M := by
  have hx := (h.integral_bound b hm hc hV).2
  have hs := Real.sqrt_le_sqrt hx
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hm] at hs
  rw [constant, le_div_iff₀ hm, le_div_iff₀ (abs_pos.mpr hc)]
  exact le_trans (le_of_eq (by ring)) hs

#print axioms exhaust
#print axioms Envelope.integral_bound
#print axioms Envelope.sqrt_bound
end ADM.Cone.Volume.WKB

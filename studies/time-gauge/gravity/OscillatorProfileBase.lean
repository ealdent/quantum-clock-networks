import OscillatorStates
import Variation

/-! # Strong convergence of polynomial vectors with moving creation profiles -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Profile
open TorusSpace Filter Axis
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


/-- Joint continuity on the central slice, with periodicity in space. -/
def Joint (F : ℝ → R) : Prop :=
  ∀ x : Point, ContinuousAt (fun y : ℝ × Point => eval y.2 (F y.1)) (0,x)

theorem Joint.mul {F G : ℝ → R} (h : Joint F) (k : Joint G) :
    Joint (fun t => F t * G t) := by
  intro x
  simpa only [map_mul] using (h x).mul (k x)

private theorem avg_bound (a : R) {ε : ℝ} (h : ∀ x, |eval x a| < ε) : |avg a| < ε := by
  have l := avg_pos (ε • (1:R) + a) (fun x => by
    rw [map_add, map_smul, map_one, smul_eq_mul, mul_one]
    linarith [(abs_lt.mp (h x)).1])
  have u := avg_pos (ε • (1:R) - a) (fun x => by
    rw [map_sub, map_smul, map_one, smul_eq_mul, mul_one]
    exact sub_pos.mpr (abs_lt.mp (h x)).2)
  rw [map_add, map_smul, avg_one, smul_eq_mul, mul_one] at l
  rw [map_sub, map_smul, avg_one, smul_eq_mul, mul_one] at u
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem Joint.average {F : ℝ → R} (h : Joint F) :
    ContinuousAt (fun t => avg (F t)) 0 := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have near : ∀ᶠ t in 𝓝 0, ∀ x, |eval x (F t - F 0)| < ε := by
    apply uniform_cell (fun t => F t - F 0) (fun v => |v| < ε)
    intro x
    have c : ContinuousAt (fun y : ℝ × Point => |eval y.2 (F y.1 - F 0)|) (0,x) := by
      simpa only [map_sub] using ((h x).sub (Variation.fixed (F 0) x)).abs
    exact c.tendsto.eventually (gt_mem_nhds (by simp [hε]))
  filter_upwards [near] with t ht
  rw [Real.dist_eq, ←map_sub]
  exact avg_bound _ ht

theorem Joint.pair {F G : ℝ → R} (h : Joint F) (k : Joint G) :
    ContinuousAt (fun t => B (F t) (G t)) 0 :=
  Complex.continuous_ofReal.continuousAt.comp (h.mul k).average

/-- Finite sums of products of creation operators with jointly continuous
labels, with continuous scalar coefficients. No uniform particle bound
on the Hilbert completion is assumed. -/
inductive Curve : (ℝ → P) → Prop
  | const (z : ℂ) : Curve (fun _ => lit z)
  | add {p q} : Curve p → Curve q → Curve (fun t => p t + q t)
  | scale {c : ℝ → ℂ} {p} : ContinuousAt c 0 → Curve p → Curve (fun t => c t • p t)
  | up {F p} : Joint F → Curve p → Curve (fun t => rise (F t) (p t))

namespace Curve

theorem constant (p : P) : Curve (fun _ => p) := by
  induction p using creation_induction with
  | const z => exact .const z
  | add p q ih ik => exact .add ih ik
  | scale a p ih => exact .scale continuousAt_const ih
  | step f p ih => exact .up (Variation.fixed f) ih

theorem sub {p q} (h : Curve p) (k : Curve q) : Curve (fun t => p t - q t) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using
    h.add (Curve.scale (c := fun _ => (-1:ℂ)) continuousAt_const k)

theorem down {F p} (h : Curve p) (hf : Joint F) :
    Curve (fun t => d (F t) (p t)) := by
  induction h with
  | const z => simp only [d_lit]; exact constant _
  | add _ _ ih ik => simp only [map_add]; exact ih.add ik
  | scale hc _ ih => simp only [map_smul]; exact .scale hc ih
  | up hg hp ih =>
    simp only [cross]
    exact .add (.scale (hg.pair hf) hp) (.up hg ih)

theorem empty (z : ℂ) {p} (h : Curve p) :
    ContinuousAt (fun t => form (lit z) (p t)) 0 := by
  induction h with
  | const w => exact continuousAt_const
  | add _ _ ih ik => simp only [map_add]; exact ih.add ik
  | scale hc _ ih => simp only [map_smul,smul_eq_mul]; exact hc.mul ih
  | up _ _ _ =>
    simp only [rise_swap,d_lit,map_zero,LinearMap.zero_apply]
    exact continuousAt_const

theorem pairing {p q} (h : Curve p) (k : Curve q) :
    ContinuousAt (fun t => form (p t) (q t)) 0 := by
  induction h generalizing q with
  | const z => exact k.empty z
  | add _ _ ih ik =>
    simp only [map_add,LinearMap.add_apply]
    exact (ih k).add (ik k)
  | scale hc _ ih =>
    simp only [map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul]
    exact hc.star.mul (ih k)
  | up hf _ ih =>
    simp only [rise_form]
    exact ih (k.down hf)

theorem strong {p} (h : Curve p) :
    ContinuousAt (fun t => embed (p t)) 0 := by
  have a := h.sub (constant (p 0))
  have b := (a.pairing a).tendsto
  have c := (Real.continuous_sqrt.comp Complex.continuous_re).continuousAt.tendsto.comp b
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have e (q : P) : Real.sqrt (form q q).re = ‖embed q‖ := by
    rw [←embed_inner]
    change √(RCLike.re ⟪embed q,embed q⟫_ℂ) = _
    rw [←norm_sq_eq_re_inner, Real.sqrt_sq (norm_nonneg _)]
  simp only [Function.comp_def,e] at c
  simp only [map_sub,dist_eq_norm,sub_self,map_zero,norm_zero] at c ⊢
  exact c

end Curve

#print axioms Joint.average
#print axioms Curve.pairing
#print axioms Curve.strong
end ADM.Quantum.HalfFock.Oscillator.Profile

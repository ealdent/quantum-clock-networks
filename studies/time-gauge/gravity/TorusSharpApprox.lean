import TorusSharpApproxPoly
import TorusSharpUnitary

/-! # Strong recovery on the full domain of the position multiplier -/
noncomputable section
namespace ADM.Quantum.Sharp
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace
set_option maxHeartbeats 920000

variable {a k t y : ℝ}

private theorem position_sq (v w : Position) :
    (∫ t : ℝ, ‖v t - w t‖ ^ 2) = ‖v-w‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ),L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜:=ℂ) (v-w) (v-w))]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub v w] with t ht
  rw [ht,Pi.sub_apply,inner_self_eq_norm_sq]

/-- A common linear growth bound is enough even when no uniform bound on
the operator norms is available. The multiplier equalities are almost
everywhere statements for arbitrary L² representatives. -/
theorem position_multiplier_limit (b : ℕ → ℝ → ℝ)
    (hb : ∀ n t, |b n t| ≤ |t|+1) (hl : ∀ t, Tendsto (fun n => b n t) atTop (𝓝 t))
    (v w : Position) (u : ℕ → Position)
    (hw : ⇑w =ᵐ[volume] fun t => (t:ℂ) * v t)
    (hu : ∀ n, ⇑(u n) =ᵐ[volume] fun t => (b n t : ℂ) * v t) :
    Tendsto u atTop (𝓝 w) := by
  let H := fun t : ℝ => (2 * ‖w t‖ + ‖v t‖)^2
  let F := fun (n : ℕ) (t : ℝ) => ‖u n t - w t‖^2
  have hi : Integrable H :=
    (((Lp.memLp w).norm.const_mul 2).add (Lp.memLp v).norm).integrable_sq
  have hm (n : ℕ) : AEStronglyMeasurable (F n) volume :=
    (((Lp.stronglyMeasurable (u n)).measurable.sub
      (Lp.stronglyMeasurable w).measurable).norm.pow_const 2).aestronglyMeasurable
  have hle (n : ℕ) : ∀ᵐ t ∂volume, ‖F n t‖ ≤ H t := by
    filter_upwards [hw,hu n] with t ht hn
    have hv : ‖u n t‖ ≤ ‖w t‖ + ‖v t‖ := by
      rw [hn,ht,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (hb n t) (norm_nonneg _)).trans_eq (by ring)
    unfold F H
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) _
    linarith only [hv]
  have ht : ∀ᵐ t ∂volume, Tendsto (fun n => F n t) atTop (𝓝 0) := by
    filter_upwards [hw,ae_all_iff.mpr hu] with t hwt hut
    have hx : Tendsto (fun n => u n t) atTop (𝓝 (w t)) := by
      rw [hwt]
      exact (((Complex.continuous_ofReal.tendsto _).comp (hl t)).mul_const (v t)).congr'
        (Eventually.of_forall fun n => (hut n).symm)
    simpa only [F,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] using
      ((hx.sub_const (w t)).norm.pow 2)
  have hd := tendsto_integral_of_dominated_convergence (f:=fun _ => (0:ℝ)) H hm hi hle ht
  have hy : Tendsto (fun n => ‖u n - w‖ ^ 2) atTop (𝓝 0) := by
    simpa only [F,position_sq,integral_zero] using hd
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hy.sqrt

/-- One sequence of polynomials of the bounded reading converges to
multiplication by the unbounded coordinate on every vector in its domain. -/
theorem spectral_limit (ha : 0 < a) (hk : 0 < k) (v w : Position) (u : ℕ → Position)
    (hw : ⇑w =ᵐ[volume] fun t => (t:ℂ) * v t)
    (hu : ∀ n, ⇑(u n) =ᵐ[volume] fun t =>
      Complex.ofReal ((polynomials ha hk n).eval (smear (meter a k) t)) * v t) :
    Tendsto u atTop (𝓝 w) :=
  position_multiplier_limit (fun n t => (polynomials ha hk n).eval (smear (meter a k) t))
    (polynomials_bound ha hk) (polynomials_limit ha hk) v w u hw hu

#print axioms position_multiplier_limit
#print axioms spectral_limit

end ADM.Quantum.Sharp

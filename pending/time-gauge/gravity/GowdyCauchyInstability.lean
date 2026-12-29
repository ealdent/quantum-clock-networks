import GowdyCauchyDrift
import GowdyCauchyCutoff

/-!
# Divergence of the reconstructed metric response

An arbitrary sequence of classical vacuum developments that approaches
a trace of infinite total power must have divergent integrated γ drift.
The multiplicative statement uses two actual components of the metric
in the fixed areal chart, cancelling any choice of the constant in γ.
-/
noncomputable section
namespace ADM.Gowdy.Cauchy
open Real Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 800000

variable {D : ℕ → Data} {c : ℕ → ℝ} {φ γ : ℕ → Field} {s t a b : ℝ} {z : UV.Paired}

/-- Product of metric entries in the x and z directions at fixed area and x. -/
def xz (g : Tensor4) (t x : ℝ) := g 1 1 (t,x) * g 3 3 (t,x)

theorem metric_xz (f u : Field) (t x : ℝ) :
    xz (metric f u) t x = exp (u (t,x)) := by
  change exp (u (t,x) - f (t,x)) * exp (f (t,x)) = _
  rw [← Real.exp_add,sub_add_cancel]

def UnboundedRatio (g : ℕ → Tensor4) (a b : ℝ) : Prop :=
  ∀ M : ℝ, ∀ᶠ j in atTop, ∃ x ∈ Icc 0 (2*π), exp M * xz (g j) a x < xz (g j) b x

theorem drift_diverges (hd : ∀ j, Development (D j) t (c j) (φ j) (γ j))
    (ht : 0 < t) (hz : ¬ finitePower z) (h : Approximates D z) (ha : 0 < a) (hab : a < b) :
    Tendsto (fun j => total (γ j) b 0 - total (γ j) a 0) atTop atTop :=
  tendsto_atTop_mono (fun j => (hd j).drift_lower ht ha hab)
    ((gradient_diverges (fun j => ((hd j).necessary ht).1) h hz).const_mul_atTop
      (driftWeight_pos ht ha hab))

theorem metric_ratio_unbounded (hd : ∀ j, Development (D j) t (c j) (φ j) (γ j))
    (ht : 0 < t) (hz : ¬ finitePower z) (h : Approximates D z) (ha : 0 < a) (hab : a < b) :
    UnboundedRatio (fun j => metric (φ j) (γ j)) a b := by
  intro M
  filter_upwards [(drift_diverges hd ht hz h ha hab).eventually
    (eventually_gt_atTop (2*π*M))] with j hj
  have hg : ContinuousOn (γ j) halfPlane := ContDiffOn.continuousOn (hd j).potential
  have hb := space_cont hg (ha.trans hab)
  have h₀ := space_cont hg ha
  by_contra! hn
  have he : (∫ x in 0..2*π, γ j (b,x) - γ j (a,x)) ≤ ∫ _ in 0..2*π, M := by
    refine intervalIntegral.integral_mono_on (by positivity)
      ((hb.sub h₀).intervalIntegrable _ _) intervalIntegrable_const ?_
    intro x hx
    have hh := hn x hx
    rw [metric_xz,metric_xz,← Real.exp_add,Real.exp_le_exp] at hh
    exact sub_le_iff_le_add.mpr hh
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    intervalIntegral.integral_sub (hb.intervalIntegrable _ _) (h₀.intervalIntegrable _ _)] at he
  simp only [total,zero_add] at hj
  exact (not_le.mpr hj) he

theorem noisy_rough (hs : 0 < s) (ht : 0 < t) :
    ∀ᵐ z ∂UV.bothQ s t, ∀ (θ : UV.Tower) (e : UV.Paired), finitePower e →
      ¬ finitePower (UV.turn θ z + e) := by
  filter_upwards [rotated_rough hs ht] with z hz
  intro θ e he h
  exact hz θ (by simpa only [add_neg_cancel_right] using h.add he.neg)

/-- A single event of full measure works for arbitrary phase rotations,
finite-power perturbations, cutoffs, initial constants and positive slabs. -/
theorem gaussian_instability (hs : 0 < s) (ht : 0 < t) :
    ∀ᵐ z ∂UV.bothQ s t, ∀ (θ : UV.Tower) (e : UV.Paired), finitePower e →
      ∀ (D : ℕ → Data) (c : ℕ → ℝ) (φ γ : ℕ → Field),
      (∀ j, Development (D j) t (c j) (φ j) (γ j)) →
      Approximates D (UV.turn θ z + e) →
      ∀ a b : ℝ, 0 < a → a < b →
        Tendsto (fun j => total (γ j) b 0 - total (γ j) a 0) atTop atTop ∧
        UnboundedRatio (fun j => metric (φ j) (γ j)) a b := by
  filter_upwards [noisy_rough hs ht] with z hz
  intro θ e he D c φ γ hd h a b ha hab
  exact ⟨drift_diverges hd ht (hz θ e he) h ha hab,
    metric_ratio_unbounded hd ht (hz θ e he) h ha hab⟩

/-- Nonvacuity with concrete zero-momentum Fourier truncations. -/
theorem gaussian_truncations (hs : 0 < s) (ht : 0 < t) :
    ∀ᵐ z ∂UV.bothQ s t, ∀ (θ : UV.Tower) (e : UV.Paired), finitePower e →
      ∀ c : ℕ → ℝ, let w := UV.turn θ z + e
      let D := truncated w
      let φ := fun j => (D j).solution t
      let γ := fun j => (D j).gamma t (c j)
      Approximates D w ∧ (∀ j, Development (D j) t (c j) (φ j) (γ j)) ∧
      ∀ a b : ℝ, 0 < a → a < b →
        Tendsto (fun j => total (γ j) b 0 - total (γ j) a 0) atTop atTop ∧
        UnboundedRatio (fun j => metric (φ j) (γ j)) a b := by
  filter_upwards [gaussian_instability hs ht] with z hz
  intro θ e he c w D φ γ
  have hd (j : ℕ) : Development (D j) t (c j) (φ j) (γ j) :=
    truncated_develop w j ht (c j)
  exact ⟨truncated_approximates w,hd,hz θ e he D c φ γ hd (truncated_approximates w)⟩

#print axioms metric_xz
#print axioms drift_diverges
#print axioms metric_ratio_unbounded
#print axioms noisy_rough
#print axioms gaussian_instability
#print axioms gaussian_truncations
end ADM.Gowdy.Cauchy

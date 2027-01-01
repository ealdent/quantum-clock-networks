import TorusMovingWeylCurvature
import TorusStripeContraction

/-! # Joint regularity of the four-dimensional Weyl contraction -/
noncomputable section
namespace ADM.Quantum.Motion.Moving.Weyl
open TorusSpace TorusAtlas
open TorusAtlas.Homogeneous (Tangent)
open TorusAtlas.Spacetime (Axis)
open scoped ContDiff
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s H τ : ℝ} {u : Atlas s (-4*H)} {γ : ℝ → TorusAtlas.State}

theorem tensor4_smooth (b : Gauge u) (hd : Ball s u.t (γ τ)) (hg : ContDiffAt ℝ ∞ γ τ)
    (x : Point) (i j k l : Axis) :
    ContDiffAt ℝ ∞ (fun y : Tangent => Stripe.tensor4 b γ y.1 y.2 i j k l) (τ,x) := by
  have h := Homogeneous.path_regular b hd hg
  have hδ (r d : Axis) : ContDiffAt ℝ ∞ (fun y : Tangent =>
      if i = r then Spacetime.Geometry.metric b γ y.1 y.2 d j else 0) (τ,x) := by
    by_cases he : i = r
    · simp only [if_pos he]
      exact metric_smooth h x d j
    · simp only [if_neg he]
      exact contDiffAt_const
  exact (riemann_smooth b hd hg x i j k l).sub
    (contDiffAt_const.mul ((hδ k l).sub (hδ l k)))

private theorem square_smooth {z : Tangent} {m w : Tangent → Axis → Axis → ℝ}
    {C : Tangent → Stripe.Four}
    (hm : ∀ i j, ContDiffAt ℝ ∞ (fun y => m y i j) z)
    (hw : ∀ i j, ContDiffAt ℝ ∞ (fun y => w y i j) z)
    (hC : ∀ i j k l, ContDiffAt ℝ ∞ (fun y => C y i j k l) z) :
    ContDiffAt ℝ ∞ (fun y => Stripe.square4 (m y) (w y) (C y)) z := by
  have hd (i j k l : Axis) : ContDiffAt ℝ ∞
      (fun y => Stripe.dual (m y) (w y) (C y) i j k l) z := by
    unfold Stripe.dual
    refine ContDiffAt.sum fun a _ => (hm i a).mul ?_
    refine ContDiffAt.sum fun b _ => (hw j b).mul ?_
    refine ContDiffAt.sum fun c _ => (hw k c).mul ?_
    exact ContDiffAt.sum fun d _ => (hw l d).mul (hC a b c d)
  unfold Stripe.square4
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ =>
    ContDiffAt.sum fun l _ => (hC i j k l).mul (hd i j k l)

/-- Regularity of the actual metric contraction, without a diagonal-frame
assumption away from the initial slice. -/
theorem scalar4_smooth (b : Gauge u) (hd : Ball s u.t (γ τ)) (hg : ContDiffAt ℝ ∞ γ τ)
    (x : Point) :
    ContDiffAt ℝ ∞ (fun y : Tangent => Stripe.scalar4 b γ y.1 y.2) (τ,x) :=
  square_smooth (m := fun y => Spacetime.Geometry.metric b γ y.1 y.2)
    (w := fun y => Spacetime.Geometry.inverse u γ y.1 y.2)
    (C := fun y => Stripe.tensor4 b γ y.1 y.2)
    (metric_smooth (Homogeneous.path_regular b hd hg) x)
    (inverse_smooth hd hg x) (tensor4_smooth b hd hg x)

#print axioms tensor4_smooth
#print axioms scalar4_smooth

end ADM.Quantum.Motion.Moving.Weyl

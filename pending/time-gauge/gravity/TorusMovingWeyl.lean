import TorusMovingWeylScalar
import TorusMovingFlowSegment
import TorusStripe

/-! # Persistence of opposite spacetime Weyl signs on the moving Einstein stripe -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open TorusSpace TorusAtlas Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

namespace Segment
variable {s H p a T ε : ℝ} {u : Atlas s (-4*H)} {γ : ℝ → Input}
  (q : Segment u a T ε γ)
include q

/-- Smoothness throughout the open interval, also for data beyond the stripe family. -/
theorem scalar4_smooth (b : Gauge u) (x : Point) :
    ContDiffOn ℝ ∞ (fun t => Stripe.scalar4 b γ t x) (Ioo (-ε) ε) := by
  intro t ht
  have h := Weyl.scalar4_smooth b (q.solution t ht).1 (q.smooth t ht) x
  exact (h.comp (f := fun r : ℝ => (r,x)) t
    (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt

theorem scalar4_continuousOn (b : Gauge u) (x : Point) :
    ContinuousOn (fun t => Stripe.scalar4 b γ t x) (Ioo (-ε) ε) :=
  (q.scalar4_smooth b x).continuousOn

/-- On the Einstein development, the full spacetime contraction stays negative
at the node and positive at the crest on a common neighborhood of launch. -/
theorem stripe_weyl (hi : γ 0 = Stripe.data s H p) (hp : Stripe.SmallWave p)
    (hn : p ≠ 0) (b : Gauge u) :
    ∀ᶠ t in 𝓝 (0:ℝ), Stripe.scalar4 b γ t Stripe.node < 0 ∧
      0 < Stripe.scalar4 b γ t 0 := by
  have h0 := q.in_time q.zero
  have hs : ContDiffOn ℝ ∞ γ (Ioo (-ε) ε) := fun r hr => (q.smooth r hr).contDiffWithinAt
  have hz := (Stripe.einstein_stripe q.solution isOpen_Ioo isPreconnected_Ioo hs h0 hi hp hn b).2
  have hc (x : Point) := (q.scalar4_continuousOn b x).continuousAt (isOpen_Ioo.mem_nhds h0)
  exact ((hc Stripe.node).eventually (gt_mem_nhds hz.1)).and
    ((hc 0).eventually (lt_mem_nhds hz.2))

/-- A nondegenerate closed interval inside the development. The segment allows
T = 0, so the radius is bounded by the open time margin ε. -/
theorem stripe_weyl_interval (hi : γ 0 = Stripe.data s H p) (hp : Stripe.SmallWave p)
    (hn : p ≠ 0) (b : Gauge u) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ ∀ t ∈ Icc (-r) r,
      Stripe.scalar4 b γ t Stripe.node < 0 ∧ 0 < Stripe.scalar4 b γ t 0 := by
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (q.stripe_weyl hi hp hn b)
  have hε : 0 < ε := q.time.trans_lt q.margin
  refine ⟨min (ε/2) (δ/2),lt_min (half_pos hε) (half_pos hδ),
    (min_le_left _ _).trans_lt (half_lt_self hε),fun t ht => hsub ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero]
  exact (abs_le.mpr ht).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ))

#print axioms scalar4_smooth
#print axioms scalar4_continuousOn
#print axioms stripe_weyl
#print axioms stripe_weyl_interval

end Segment
end ADM.Quantum.Motion.Moving

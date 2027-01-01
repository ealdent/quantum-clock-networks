import TorusMovingFlowSegment
import TorusMotionFlowPropagation
import TorusStripeReadBracket

/-! # Fixed-scale curvature signal along a moving stripe trajectory -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open scoped Topology ContDiff
open LatticeCharge (Site)
open TorusAtlas
open TorusAtlas.Clip (Window)
open Osgood
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 320000
set_option maxRecDepth 4800

variable {s H a T ε p : ℝ} {u : Atlas s (-4*H)} {γ : ℝ → Input} {S : Finset Site}

/-- A finite detector held at the reference scale s, evaluated on the moving label. -/
def stripeSignal (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (S : Finset Site) (γ : ℝ → Input) (t : ℝ) : ℝ :=
  (Stripe.sensor β ρ w S).value (label β ρ γ t)

/-- The actual Hamilton equations fix the projected position velocity at launch.
No condition is placed on the support of the momentum velocity. -/
private theorem projected_rate {v : Input} (hd : Ball s u.t (Stripe.data s H p))
    (hv : TorusAtlas.Homogeneous.Rate u (Stripe.data s H p) v)
    (hp : Stripe.SmallWave p) (hS : Stripe.stripeSites ⊆ S) :
    (v.2.1.1,keep S v.2.1.2) = Stripe.rate p := by
  obtain ⟨b⟩ := TorusAtlas.gauge_exists u
  have he : frame v.2.1 = frame (Stripe.rate p) := by
    refine Project.matches_unique (frame_free _) (frame_free _) hv.position ?_
    exact Project.matches_of_all fun q => by rw [← Stripe.speed hd hp b,b.velocity hd]
  have hs := Stripe.select_projection S (u.velocity (Stripe.data s H p)) v.2.1
    (fun q => by rw [he,← Stripe.speed hd hp b,b.velocity hd])
  exact hs.symm.trans (Stripe.selected_speed hd hp hS)


private theorem frozen_smooth (s : ℝ) (S : Finset Site) {f : Input → ℝ}
    (hc : ContDiffAt ℝ 2 γ 0)
    (hf : ContDiffAt ℝ 2 f (weaken (cutoff S (s,(γ 0).2)))) :
    ContDiffAt ℝ 2 (fun t => f (weaken (cutoff S (s,(γ t).2)))) 0 := by
  have hr : ContDiffAt ℝ 2 (fun t => (s,(γ t).2)) 0 :=
    contDiffAt_const.prodMk (contDiffAt_snd.comp 0 hc)
  have hm := weaken.contDiff.contDiffAt.comp 0 ((cutoff S).contDiff.contDiffAt.comp 0 hr)
  have hh := hf.comp (f := weaken ∘ (cutoff S) ∘ (fun t => (s,(γ t).2))) 0 hm
  exact hh

private theorem frozen_deriv (s : ℝ) (S : Finset Site) {f : Input → ℝ}
    {v d : Input} (hv : HasDerivAt γ v 0) (he : cutoff S (s,(γ 0).2) = d)
    (hf : DifferentiableAt ℝ f (weaken d)) :
    HasDerivAt (fun t => f (weaken (cutoff S (s,(γ t).2))))
      (energyJet f (weaken d) (cutoff S (0,v.2))) 0 := by
  have h₁ : HasDerivAt (fun t => (s,(γ t).2)) ((0,v.2) : Input) 0 :=
    (hasDerivAt_const (0:ℝ) s).prodMk
      ((ContinuousLinearMap.snd ℝ ℝ (Coord × Coord)).hasFDerivAt.comp_hasDerivAt 0 hv)
  have h₂ := (cutoff S).hasFDerivAt.comp_hasDerivAt 0 h₁
  have hh := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (weaken.hasFDerivAt.comp_hasDerivAt 0 h₂) (by simp only [Function.comp_apply,he])
  exact hh

namespace Segment

variable (q : Segment u a T ε γ) (w : Window u a)
  (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
include q

/-- On the inner chart the finite detector evaluates an ordinary smooth
function on the cut-off coordinates, with the first coordinate frozen. -/
theorem stripe_evaluation (S : Finset Site) {t : ℝ} (ht : |t| ≤ T) :
    stripeSignal β ρ w S γ t =
      Stripe.innerClock u (weaken (cutoff S (s,(γ t).2))) := by
  have hq : ‖(γ t).2.1‖ ≤ a/4 := (norm_fst_le _).trans (q.small t ht)
  have hy : ‖(γ t).2.2‖ ≤ a/4 := (norm_snd_le _).trans (q.small t ht)
  simp only [stripeSignal,label,Stripe.sensor,Stripe.readSection,
    Stripe.recover β ρ w hq hy,Stripe.inner_eq]

private theorem stripe_germ (S : Finset Site) (hT : 0 < T) :
    stripeSignal β ρ w S γ =ᶠ[𝓝 0]
      fun t => Stripe.innerClock u (weaken (cutoff S (s,(γ t).2))) := by
  filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr hT) hT] with t ht
  exact q.stripe_evaluation w β ρ S (abs_le.mpr ht)

theorem stripe_smooth (S : Finset Site) (hT : 0 < T) :
    ContDiffAt ℝ 2 (stripeSignal β ρ w S γ) 0 := by
  have hd : Ball s u.t (s,(γ 0).2) := by
    have e : (s,(γ 0).2) = γ 0 := Prod.ext q.start.symm rfl
    rw [e]
    exact (q.solution 0 (q.in_time q.zero)).1
  have hc : ContDiffAt ℝ 2 γ 0 := (q.smooth _ (q.in_time q.zero)).of_le
    (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  have h := frozen_smooth s S hc (Stripe.inner_smooth (hd.truncate S).relaxed)
  exact h.congr_of_eventuallyEq (q.stripe_germ w β ρ S hT)

/-- The exact derivative of the fixed detector, without replacing the trajectory
by a finite-mode evolution or by a line in phase space. -/
theorem stripe_launch (hT : 0 < T) (hi : γ 0 = Stripe.data s H p)
    (hp : Stripe.SmallWave p) (hS : Stripe.stripeSites ⊆ S) :
    stripeSignal β ρ w S γ 0 = 0 ∧
      HasDerivAt (stripeSignal β ρ w S γ) (Stripe.calibration s H p) 0 := by
  obtain ⟨hd,v,hv,hr⟩ := q.solution 0 (q.in_time q.zero)
  rw [hi] at hd hr
  have he : cutoff S (s,(γ 0).2) = Stripe.data s H p := by
    rw [hi]
    exact Stripe.retain_data hS s H p
  constructor
  · rw [q.stripe_evaluation w β ρ S q.zero,he,Stripe.inner_eq,Stripe.reading_zero hd]
  have h₄ := frozen_deriv s S hv he ((Stripe.inner_smooth hd.relaxed).differentiableAt (by norm_num))
  have hm : cutoff S (0,v.2) = ((0,Stripe.rate p,(v.2.2.1,keep S v.2.2.2)) : Input) := by
    exact Prod.ext rfl (Prod.ext (projected_rate hd hr hp hS) rfl)
  rw [hm,Stripe.energy_variation hd hp] at h₄
  exact h₄.congr_of_eventuallyEq (q.stripe_germ w β ρ S hT)

/-- On a common two-sided subinterval the reading has a positive derivative
and is strictly increasing. The launch segment may contain arbitrary modes. -/
theorem stripe_signal (hT : 0 < T) (hi : γ 0 = Stripe.data s H p)
    (hp : Stripe.SmallWave p) (hn : p ≠ 0) (hS : Stripe.stripeSites ⊆ S) :
    ∃ R : ℝ, 0 < R ∧ R ≤ T ∧
      ContinuousOn (stripeSignal β ρ w S γ) (Icc (-R) R) ∧
      StrictMonoOn (stripeSignal β ρ w S γ) (Icc (-R) R) ∧ stripeSignal β ρ w S γ 0 = 0 := by
  obtain ⟨hz,hd⟩ := q.stripe_launch w β ρ hT hi hp hS
  let f := stripeSignal β ρ w S γ
  have hf : ContinuousAt (deriv f) 0 :=
    (((q.stripe_smooth w β ρ S hT).fderiv_right (m:=0) (by norm_num)).continuousAt).clm_apply
      continuousAt_const
  have he : 0 < deriv f 0 := hd.deriv.symm ▸ Stripe.calibration_pos u hn
  obtain ⟨r,hr,hm⟩ := Metric.mem_nhds_iff.mp (hf.eventually (lt_mem_nhds he))
  let R := min T (r/2)
  have h : ∀ t ∈ Icc (-R) R, 0 < deriv f t := by
    intro t ht
    apply hm
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact (abs_le.mpr ht).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr))
  have hc : ContinuousOn f (Icc (-R) R) :=
    fun t ht => (differentiableAt_of_deriv_ne_zero (h t ht).ne').continuousAt.continuousWithinAt
  exact ⟨R,lt_min hT (half_pos hr),min_le_left _ _,hc,
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hc (fun t ht => h t (interior_subset ht)),hz⟩

/-- Any positive constant used to rescale the detector into the unit ball
preserves the same calibration interval. -/
theorem stripe_scaled (hT : 0 < T) (hi : γ 0 = Stripe.data s H p)
    (hp : Stripe.SmallWave p) (hn : p ≠ 0) (hS : Stripe.stripeSites ⊆ S)
    {k : ℝ} (hk : 0 < k) :
    ∃ R : ℝ, 0 < R ∧ R ≤ T ∧
      ContinuousOn (fun t => k * stripeSignal β ρ w S γ t) (Icc (-R) R) ∧
      StrictMonoOn (fun t => k * stripeSignal β ρ w S γ t) (Icc (-R) R) ∧
      k * stripeSignal β ρ w S γ 0 = 0 := by
  obtain ⟨R,hr,ht,hc,hm,hz⟩ := q.stripe_signal w β ρ hT hi hp hn hS
  exact ⟨R,hr,ht,continuousOn_const.mul hc,
    fun _ hx _ hy hxy => mul_lt_mul_of_pos_left (hm hx hy hxy) hk,by rw [hz,mul_zero]⟩

#print axioms stripe_signal
#print axioms stripe_scaled
#print axioms stripe_evaluation
#print axioms stripe_smooth
#print axioms stripe_launch
end Segment
end ADM.Quantum.Motion.Moving

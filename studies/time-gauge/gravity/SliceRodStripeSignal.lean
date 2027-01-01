import SliceRodStripeMeter
import SliceRodStripeRate

/-! # Signed calibration and a quantitative lower bound on local resolution -/
noncomputable section
namespace ADM.Slice.Rod.StripeClock

open Quantum TorusSpace Filter Set
open scoped Topology Real ContDiff
open TorusAtlas (Atlas Gauge Ball Coord weaken frame cutoff project includeFinite)
open TorusAtlas.Clip (Labels Window domain compactSet mem_compactSet compact_subset)
open TorusAtlas.Local (JointAt)
open LatticeCharge (Site)
open NeutralPoint (Equivariant orbit_eval)
open AntiWick.Infinite (neutral)
open AntiWick.Infinite.Packet (Initialized Localized)
open Osgood (Detector)
open Real (exp)
open TorusAtlas

set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1100000
set_option maxRecDepth 4700

variable {s c a T ε H p : ℝ} {u : Atlas s c}
    {d : TorusAtlas.State} {γ : ℝ → TorusAtlas.State} {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open Motion.Moving (gain gain_pos Segment)
open Stripe (factor mass)
variable {us : Atlas s (-4*H)} (β ρ) (w : Window us a)

def signal (γ : ℝ → TorusAtlas.State) (t : ℝ) : ℝ :=
  gain (detector β ρ w) * (H * (κ β ρ w * cross (γ t)))

def slope (p : ℝ) : ℝ :=
  gain (detector β ρ w) * (16 * κ β ρ w * H^2 * exp (3*s) * factor p * mass p)

theorem slope_pos (hn : p ≠ 0) : 0 < slope β ρ w p := by
  have hs := Stripe.branch us
  have hk := κ_pos β ρ w
  have hf := Stripe.factor_pos p
  have hm := Stripe.mass_pos hn
  apply mul_pos (gain_pos _)
  positivity

theorem sensor_label (q : Segment us a T ε γ) {t : ℝ} (ht : |t| ≤ T) :
    (sensor β ρ w).value (Motion.label β ρ γ t) = signal β ρ w γ t := by
  have hq : ‖(γ t).2.1‖ ≤ a/4 := (norm_fst_le _).trans (q.small t ht)
  have hy : ‖(γ t).2.2‖ ≤ a/4 := (norm_snd_le _).trans (q.small t ht)
  change gain (detector β ρ w) * (detector β ρ w).value (Motion.label β ρ γ t) = _
  rw [detector_eq,relative_gap,Motion.label,Stripe.recover β ρ w hq hy]
  rfl

theorem signal_smooth (q : Segment us a T ε γ) :
    ContDiffAt ℝ 2 (signal β ρ w γ) 0 := by
  have hc : ContDiffAt ℝ 2 γ 0 := (q.smooth _ (q.in_time q.zero)).of_le
    (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  have he := (cross_smooth (q.solution _ (q.in_time q.zero)).1).comp 0 hc
  exact contDiffAt_const.mul (contDiffAt_const.mul (contDiffAt_const.mul he))

theorem calibration (q : Segment us a T ε γ) (hi : γ 0 = Stripe.data s H p)
    (hp : Stripe.SmallWave p) :
    signal β ρ w γ 0 = 0 ∧ HasDerivAt (signal β ρ w γ) (slope β ρ w p) 0 := by
  constructor
  · rw [signal,hi,cross_zero,mul_zero,mul_zero,mul_zero]
  have he := (((launch_rate q hi hp).const_mul (κ β ρ w)).const_mul H).const_mul
    (gain (detector β ρ w))
  unfold slope
  convert he using 1
  ring

/-- An interval chosen entirely in the classical theory. The inverse reading
has a uniform error amplification of at most twice the inverse launch slope. -/
theorem local_clock (q : Segment us a T ε γ) (hi : γ 0 = Stripe.data s H p)
    (hp : Stripe.SmallWave p) (hn : p ≠ 0) (hT : 0 < T) :
    let f := signal β ρ w γ
    ∃ R : ℝ, 0 < R ∧ R ≤ T ∧ ContinuousOn f (Icc (-R) R) ∧
      StrictMonoOn f (Icc (-R) R) ∧ f 0 = 0 ∧
      ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, x ≤ y →
        slope β ρ w p / 2 * (y - x) ≤ f y - f x := by
  let f := signal β ρ w γ
  obtain ⟨hz,hd⟩ := calibration β ρ w q hi hp
  have hf : ContinuousAt (deriv f) 0 :=
    ((signal_smooth β ρ w q).fderiv_right (m:=0) (by norm_num)).continuousAt.clm_apply
      continuousAt_const
  have hs := slope_pos β ρ w hn
  have he : slope β ρ w p / 2 < deriv f 0 := hd.deriv.symm ▸ half_lt_self hs
  obtain ⟨r,hr,hm⟩ := Metric.mem_nhds_iff.mp (hf.eventually (lt_mem_nhds he))
  let R := min T (r/2)
  have h : ∀ t ∈ Icc (-R) R, slope β ρ w p / 2 < deriv f t := by
    intro t ht
    apply hm
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact (abs_le.mpr ht).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr))
  have hpos : ∀ t ∈ Icc (-R) R, 0 < deriv f t :=
    fun t ht => (half_pos hs).trans (h t ht)
  have diff : DifferentiableOn ℝ f (Icc (-R) R) := fun t ht =>
    (differentiableAt_of_deriv_ne_zero (hpos t ht).ne').differentiableWithinAt
  have hc := diff.continuousOn
  refine ⟨R,lt_min hT (half_pos hr),min_le_left _ _,hc,
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hc (fun t ht => hpos t (interior_subset ht)),hz,?_⟩
  intro x hx y hy hxy
  exact (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv hc (diff.mono interior_subset)
    (fun t ht => (h t (interior_subset ht)).le) x hx y hy hxy

#print axioms slope_pos
#print axioms sensor_label
#print axioms calibration
#print axioms local_clock
end ADM.Slice.Rod.StripeClock

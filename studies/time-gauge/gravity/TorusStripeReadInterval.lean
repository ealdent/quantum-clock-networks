import TorusStripeReadControl

/-! # An interval of strict increase independent of the Planck parameter -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode embed neutral)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusQuantum (Mode)
open Clip (Window)
variable {s a H p : ℝ} {u : Atlas s (-4*H)} {d : State}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S : Finset Site}
open Osgood
open AntiWick (Invariant turn)
open AntiWick.Infinite.Packet.Chart (canonical)
open AntiWick.Infinite
variable {α : Labels} {D : Detector} {P : Probe (Mode S)}
  {f : Labels → ℝ} {g : (Mode S → ℂ) → ℝ} {r : ℝ}

variable {ψ : Preparation}

theorem joint_bracket (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (hl : Localized α ψ) (hp : BddTwo P) (he : D.Lifts (embed S) P) :
    Tendsto (fun y : ℝ × ℝ =>
      ‖heisenbergOp β ρ w D y.1 y.2 (packetState β ρ w ψ y.1 y.2) -
        (fullBracket (unitFrame β) ρ w 0 hp α : ℂ) • packetState β ρ w ψ y.1 y.2‖)
      launchFilter (𝓝 0) := by
  let U := classicalRate β ρ w hp he
  obtain ⟨M,hM⟩ := classicalRate_bound β ρ w hp he
  have hc := joint_probe β ρ w hl (U:=U) (fullBracket_joint (unitFrame β) ρ w hp) hM
  obtain ⟨A,hA⟩ := physical_bracket β ρ w hp he
  have ht := (((atPlanck_limit β).const_mul A).comp launch_fst).add hc
  rw [mul_zero,zero_add] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [launch_pos] with y hy
  have hv := packetState_norm (β:=β) (ρ:=ρ) (w:=w) (α:=fun _ => α) hl hy y.2
  have hb := (heisenbergOp β ρ w D y.1 y.2 - quantized β (U y.2) y.1).le_of_opNorm_le
    (hA _ (atPlanck_width β y.1) y.2) (packetState β ρ w ψ y.1 y.2)
  rw [ContinuousLinearMap.sub_apply,hv,mul_one] at hb
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (quantized β (U y.2) y.1 (packetState β ρ w ψ y.1 y.2)) _).trans ?_
  exact add_le_add hb le_rfl

theorem joint_rate (w : Window u a) (h : Fits a s H p) (hp : SmallWave p)
    (hS : stripeSites ⊆ S) (hl : Localized (center β ρ s H p) ψ) :
    Tendsto (fun y : ℝ × ℝ =>
      deriv (mean β ρ w ψ (sensor β ρ w S) y.1) y.2) launchFilter (𝓝 (calibration s H p)) := by
  obtain ⟨A,hA,hc,he,hL⟩ := sensor_lift β ρ w S
  have hv := joint_bracket β ρ w hl hA hL
  rw [cylinder_bracket β ρ w _ _ hc hA,he,initial_rate β ρ w h hp hS] at hv
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [launch_pos,hv.eventually (gt_mem_nhds hε)] with y hy hε'
  have hn := packetState_norm (β:=β) (ρ:=ρ) (w:=w)
    (α:=fun _ => center β ρ s H p) hl hy y.2
  rw [Real.dist_eq,(mean_rate β ρ w hl _ hy y.2).deriv]
  exact (expect_centered _ hn _).trans_lt hε'

theorem joint_open {P : ℝ → ℝ → Prop} (hP : ∀ᶠ y in launchFilter, P y.1 y.2)
    {a : ℝ} (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ δ < a ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Set.Icc (-δ) δ, P h t := by
  obtain ⟨V,hV,W,hW,hVW⟩ := Filter.mem_prod_iff.mp hP
  obtain ⟨r,hr,hrW⟩ := Metric.mem_nhds_iff.mp hW
  refine ⟨min r a/2,by positivity,by linarith [min_le_right r a],?_⟩
  filter_upwards [hV] with h hh t ht
  refine hVW (show (h,t) ∈ V ×ˢ W from ⟨hh,hrW ?_⟩)
  rw [Metric.mem_ball,Real.dist_eq,sub_zero]
  exact (abs_le.mpr ht).trans_lt (by linarith [min_le_left r a])

/-- A finite resolution, fixed first. The same positive interval works for all
sufficiently small h, with any prescribed absolute tolerance on the slope. -/
theorem calibrated (w : Window u a) (h : Fits a s H p) (hp : SmallWave p)
    (hS : stripeSites ⊆ S) (hl : Localized (center β ρ s H p) ψ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < a ∧ ∀ᶠ l in 𝓝[>] (0:ℝ), ∀ t ∈ Set.Icc (-δ) δ,
      |deriv (mean β ρ w ψ (sensor β ρ w S) l) t - calibration s H p| < ε := by
  exact joint_open (P:=fun l t =>
    |deriv (mean β ρ w ψ (sensor β ρ w S) l) t - calibration s H p| < ε)
    (by simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (joint_rate w h hp hS hl) ε hε) w.pos

/-- The mean resolves nearby times quantitatively in either direction. -/
def Resolves (d δ : ℝ) (F : ℝ → ℝ) : Prop :=
  StrictMonoOn F (Set.Icc (-δ) δ) ∧
  ∀ x ∈ Set.Icc (-δ) δ, ∀ y ∈ Set.Icc (-δ) δ, x ≤ y →
    d/2 * (y-x) ≤ F y - F x ∧ F y - F x ≤ (3*d/2)*(y-x)

theorem resolving (w : Window u a) (h : Fits a s H p) (hp : SmallWave p) (hn : p ≠ 0)
    (hS : stripeSites ⊆ S) (hl : Localized (center β ρ s H p) ψ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < a ∧ ∀ᶠ l in 𝓝[>] (0:ℝ),
      Resolves (calibration s H p) δ (mean β ρ w ψ (sensor β ρ w S) l) := by
  have hc := calibration_pos u hn
  obtain ⟨δ,hδ,hδ',he⟩ := calibrated w h hp hS hl (half_pos hc)
  refine ⟨δ,hδ,hδ',?_⟩
  filter_upwards [self_mem_nhdsWithin,he] with l h₀ h₁
  let F := mean β ρ w ψ (sensor β ρ w S) l
  have hf : Differentiable ℝ F := fun t =>
    (mean_rate β ρ w hl _ (show 0 < l from h₀) t).differentiableAt
  have hb : ∀ t ∈ interior (Set.Icc (-δ) δ), calibration s H p/2 < deriv F t ∧
      deriv F t < 3 * calibration s H p/2 := by
    intro t ht
    have ht' : |deriv F t - calibration s H p| < calibration s H p/2 := h₁ t (interior_subset ht)
    constructor <;> linarith [(abs_lt.mp ht').1,(abs_lt.mp ht').2]
  have hcv : Convex ℝ (Set.Icc (-δ) δ) := convex_Icc (-δ) δ
  refine ⟨strictMonoOn_of_deriv_pos hcv hf.continuous.continuousOn
    (fun t ht => lt_trans (half_pos hc) (hb t ht).1), ?_⟩
  intro x hx y hy hxy
  exact ⟨hcv.mul_sub_le_image_sub_of_le_deriv hf.continuous.continuousOn hf.differentiableOn
    (fun t ht => (hb t ht).1.le) x hx y hy hxy,
    hcv.image_sub_le_mul_sub_of_deriv_le hf.continuous.continuousOn hf.differentiableOn
    (fun t ht => (hb t ht).2.le) x hx y hy hxy⟩

#print axioms joint_bracket
#print axioms joint_rate
#print axioms resolving

end ADM.Quantum.TorusAtlas.Stripe

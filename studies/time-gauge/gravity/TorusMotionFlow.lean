import TorusMotionFlowMeasure

/-! # A uniformly reliable one-copy clock on a moving homogeneous segment -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open scoped Topology ContDiff
open LatticeCharge (Site idx)
open TorusAtlas (Atlas Coord weaken shearUnit wave)
open TorusAtlas.Clip (Window Slots slots domain domain_iff compact compactSet mem_compactSet)
open TorusAtlas.Homogeneous (Trajectory)
open Osgood
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a T ε D B L C t E : ℝ} {u : Atlas s c} {w : Window u a}
  {d d₀ z v : TorusAtlas.State} {γ : ℝ → TorusAtlas.State}

open AntiWick.Infinite
open AntiWick.Infinite.Packet (Labels Localized Initialized)
variable {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ψ : ℝ → ↥neutral}

open TorusAtlas.Homogeneous (Clock signal initialSpeed)
open Osgood.Pair
variable {j : Fin 5} {p r R ξ h δ η : ℝ} {n : ℕ} {Y : ↥neutral}

namespace Readout

/-- For any fixed tolerance and confidence target, each resolution n
meeting this explicit condition works throughout the observation interval
as soon as the continuum packet residual is sufficiently small. -/
theorem reliable (q : Segment u a T ε γ) (w : Window u a) (b : WaveBounds u a)
    (hp : Localized (label β ρ γ 0) ψ) (hc : Clock u j p ξ γ) (hm : T < ξ)
    (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n : ℕ, 0 < n →
      1/(n:ℝ) < (speed u a j p / 2 * η)^2 * δ / 2 →
      ∀ t : ℝ, |t| ≤ T →
        failure u a T γ j ρ h n (packetState β ρ w ψ h t) t η < δ := by
  have hv := speed_pos w.pos hc
  have hg : 0 < (speed u a j p / 2 * η)^2 := by positivity
  have hk := half_pos (mul_pos hg hδ)
  filter_upwards [self_mem_nhdsWithin,strong q w b hp j _ (Real.sqrt_pos.mpr hk)]
    with h hh hs n hn he t ht
  have hunit : ‖packetState β ρ w ψ h t‖ = 1 :=
    packetState_norm (α:=label β ρ γ) hp hh t
  have hnorm := (abs_lt.mp (hs t ht)).2
  have hsmall := pow_lt_pow_left₀ hnorm (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [Real.sq_sqrt hk.le] at hsmall
  apply (mul_lt_mul_iff_right₀ hg).mp
  exact (failure_bound q w.pos hc hm ht hn hunit hη).trans_lt
    ((add_lt_add hsmall he).trans_eq (add_halves _))

/-- A single finite result table works for the full segment. Neither the
number of outcomes nor the decoder needs the actual observation time. -/
theorem finite_clock (q : Segment u a T ε γ) (w : Window u a) (b : WaveBounds u a)
    (hp : Localized (label β ρ γ 0) ψ) (hc : Clock u j p ξ γ) (hm : T < ξ)
    (hη : 0 < η) (hδ : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧ (∀ h, Sample.IsPOVM (measurement a ρ j h n)) ∧
      (∀ k, |report u a T γ j n k| ≤ T) ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t : ℝ, |t| ≤ T →
        failure u a T γ j ρ h n (packetState β ρ w ψ h t) t η < δ := by
  have hv := speed_pos w.pos hc
  have hk : 0 < (speed u a j p / 2 * η)^2 * δ / 2 := by positivity
  obtain ⟨n,hn,hcost⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hk))).exists
  exact ⟨n,hn,fun _ => povm _ _ _ _ _,report_inside q _ _,
    (reliable q w b hp hc hm hη hδ).mono fun _ h => h n hn hcost⟩

/-- Every diverging schedule gives uniform consistency. The argument makes
no quantitative assertion about how rapidly h must approach zero. -/
theorem consistency (q : Segment u a T ε γ) (w : Window u a) (b : WaveBounds u a)
    (hp : Localized (label β ρ γ 0) ψ) (hc : Clock u j p ξ γ) (hm : T < ξ)
    {N : ℝ → ℕ} (hN : Tendsto N (𝓝[>] (0:ℝ)) atTop) (hη : 0 < η) :
    TendstoUniformlyOn (fun h t =>
      failure u a T γ j ρ h (N h) (packetState β ρ w ψ h t) t η)
      (fun _ => 0) (𝓝[>] (0:ℝ)) (Icc (-T) T) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_
  have hv := speed_pos w.pos hc
  have hk : 0 < (speed u a j p / 2 * η)^2 * δ / 2 := by positivity
  filter_upwards [self_mem_nhdsWithin,reliable q w b hp hc hm hη hδ,
    hN.eventually (eventually_gt_atTop 0),
    (tendsto_one_div_atTop_nhds_zero_nat.comp hN).eventually (gt_mem_nhds hk)]
    with h hh hy hn he t ht
  have hunit : ‖packetState β ρ w ψ h t‖ = 1 :=
    packetState_norm (α:=label β ρ γ) hp hh t
  have h₀ := (failure_range u a T γ j ρ h (N h) hunit t η).1
  rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg h₀]
  exact hy _ hn he t (abs_le.mpr ht)

/-- Explicit normalized charge-zero coherent launch and predetermined
finite outcome count floor(1/h)+2. -/
theorem coherent_clock (q : Segment u a T ε γ) (w : Window u a) (b : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (hc : Clock u j p ξ γ) (hm : T < ξ)
    (hη : 0 < η) :
    TendstoUniformlyOn (fun h t =>
      failure u a T γ j ρ h (Sample.resolution h) (packetState β ρ w (q.packet β ρ) h t) t η)
      (fun _ => 0) (𝓝[>] (0:ℝ)) (Icc (-T) T) :=
  consistency q w b (q.localized β ρ) hc hm Sample.resolution_limit hη

#print axioms reliable
#print axioms finite_clock
#print axioms consistency
#print axioms coherent_clock
end Readout

end ADM.Quantum.Motion

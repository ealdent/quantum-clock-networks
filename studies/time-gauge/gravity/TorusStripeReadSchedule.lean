import TorusStripeReadSmear

/-! # Joint choice of detector resolution and a positive reading scale -/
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

/-- A launch schedule with a positive scale τ and a vanishing relative error η.
All norms refer to the exact neutral evolution. -/
structure Schedule (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (ψ : Preparation) (L : ℝ) (B : ℝ → Detector) (τ η : ℝ → ℝ) : Prop where
  scale : ∀ h, 0 < h → 0 < τ h
  precision : ∀ h, 0 < η h
  shrink : Tendsto τ (𝓝[>] 0) (𝓝 0)
  accurate : Tendsto η (𝓝[>] 0) (𝓝 0)
  noise : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ v : ↥AntiWick.Infinite.neutral, ‖v‖ = 1 →
    ‖((B h).dilate (atPlanck β h).unit).toProbe.residual v.val‖ ≤ τ h * η h
  budget : ∀ᶠ h in 𝓝[>] (0:ℝ), ‖quantized β (B h) h (ψ h)‖ ≤ τ h * η h ∧
    ∀ t : ℝ, |t| * η h ≤ τ h → |t| < a ∧
      ‖heisenbergOp β ρ w (B h) h t (packetState β ρ w ψ h t) -
       (L:ℂ) • packetState β ρ w ψ h t‖ ≤ η h

theorem select_level (P : ℕ → ℝ → Prop) (hp : ∀ k, ∀ᶠ h in 𝓝[>] (0:ℝ), P k h) :
    ∃ n : ℝ → ℕ, Tendsto n (𝓝[>] 0) atTop ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), P (n h) h := by
  classical
  let n (h : ℝ) := Nat.findGreatest (fun k => P k h) ⌊h⁻¹⌋₊
  have hN : Tendsto (fun h : ℝ => ⌊h⁻¹⌋₊) (𝓝[>] 0) atTop :=
    tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero
  refine ⟨n,tendsto_atTop.mpr fun k => ?_,?_⟩
  · filter_upwards [hp k,hN.eventually (eventually_ge_atTop k)] with h hh h'
    exact Nat.le_findGreatest (P:=fun j => P j h) h' hh
  · filter_upwards [hp 0] with h hh
    exact Nat.findGreatest_spec (P:=fun j => P j h) (Nat.zero_le _) hh

theorem arrange (w : Window u a) (h : Fits a s H p) (hp : SmallWave p)
    (hl : Localized (center β ρ s H p) ψ) (F : ℕ → Finset Site)
    (ha : ∀ k, stripeSites ⊆ F k) :
    ∃ (n : ℝ → ℕ) (τ η : ℝ → ℝ), Tendsto n (𝓝[>] 0) atTop ∧
      Schedule β ρ w ψ (calibration s H p) (fun l => sensor β ρ w (F (n l))) τ η := by
  let η (k : ℕ) := 1 / ((k:ℝ)+1)
  have hη (k : ℕ) : 0 < η k := by unfold η; positivity
  let B (k : ℕ) := sensor β ρ w (F k)
  let drift (k : ℕ) (l t : ℝ) :=
    ‖heisenbergOp β ρ w (B k) l t (packetState β ρ w ψ l t) -
      (calibration s H p:ℂ) • packetState β ρ w ψ l t‖
  have step (k : ℕ) : ∃ δ : ℝ, 0 < δ ∧ δ < a ∧ ∀ᶠ l in 𝓝[>] (0:ℝ),
      ∀ t ∈ Set.Icc (-δ) δ, drift k l t < η k :=
    joint_open (P:=fun l t => drift k l t < η k)
      ((joint_sensor w h hp (ha k) hl).eventually (gt_mem_nhds (hη k))) w.pos
  choose δ hd ha' he using step
  let τ (k : ℕ) := min (δ k) 1 * η k
  have ht (k : ℕ) : 0 < τ k := mul_pos (lt_min (hd k) zero_lt_one) (hη k)
  have hP (k : ℕ) : ∀ᶠ l in 𝓝[>] (0:ℝ),
      ‖quantized β (B k) l (ψ l)‖ ≤ τ k * η k ∧
        ∀ t : ℝ, |t| * η k ≤ τ k → |t| < a ∧ drift k l t ≤ η k := by
    have hn := sensor_concentration w h (ha k) hl
    filter_upwards [hn.eventually (gt_mem_nhds (mul_pos (ht k) (hη k))),he k] with l hl' he'
    refine ⟨hl'.le,fun t ht' => ?_⟩
    have hb : |t| ≤ δ k :=
      (le_of_mul_le_mul_right ht' (hη k)).trans (min_le_left _ _)
    exact ⟨hb.trans_lt (ha' k),(he' t (abs_le.mp hb)).le⟩
  obtain ⟨n,hn,hdiag⟩ := select_level _ (fun k =>
    (sensor_noise β ρ w (F k) (mul_pos (ht k) (hη k))).and (hP k))
  have hlim : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htlim : Tendsto τ atTop (𝓝 0) := squeeze_zero
    (fun k => (ht k).le) (fun k => mul_le_of_le_one_left (hη k).le (min_le_right _ _)) hlim
  exact ⟨n,τ ∘ n,η ∘ n,hn,fun _ _ => ht _,fun y => hη _,htlim.comp hn,hlim.comp hn,
    hdiag.mono (fun _ e => e.1),hdiag.mono (fun _ e => e.2)⟩

/-- A single fixed detector is enough. -/
theorem fixed_schedule (w : Window u a) (h : Fits a s H p) (hp : SmallWave p)
    (hS : stripeSites ⊆ S) (hl : Localized (center β ρ s H p) ψ) :
    ∃ τ η, Schedule β ρ w ψ (calibration s H p) (fun _ => sensor β ρ w S) τ η := by
  obtain ⟨_,τ,η,_,hq⟩ := arrange w h hp hl (fun _ => S) (fun _ => hS)
  exact ⟨τ,η,hq⟩

/-- Arbitrary exhaustion, slowed down to retain the launch signal at every h. -/
theorem refining (w : Window u a) (h : Fits a s H p) (hp : SmallWave p)
    (hl : Localized (center β ρ s H p) ψ) :
    ∃ (R : ℝ → Finset Site) (τ η : ℝ → ℝ),
      (∀ l, stripeSites ⊆ R l) ∧ Tendsto R (𝓝[>] 0) atTop ∧
      Tendsto (fun l => ‖quantized β (sensor β ρ w (R l)) l - quantized β (clock β ρ w) l‖)
        (𝓝[>] 0) (𝓝 0) ∧
      Schedule β ρ w ψ (calibration s H p) (fun l => sensor β ρ w (R l)) τ η := by
  obtain ⟨F,hF⟩ := Filter.exists_seq_tendsto (atTop : Filter (Finset Site))
  let G := fun n => stripeSites ∪ F n
  have hg : ∀ n, stripeSites ⊆ G n := fun n => Finset.subset_union_left
  have hg' : Tendsto G atTop atTop :=
    tendsto_atTop_mono (fun _ => Finset.subset_union_right) hF
  obtain ⟨n,τ,η,hn,hq⟩ := arrange w h hp hl G hg
  refine ⟨G ∘ n,τ,η,fun _ => hg _,hg'.comp hn,?_,hq⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [(hg'.comp hn).eventually (detector_limit β ρ w (half_pos hε))] with l hL
  rw [Real.dist_eq,sub_zero,abs_lt]
  refine ⟨(neg_lt_zero.mpr hε).trans_le (by positivity),?_⟩
  exact (hL (atPlanck β l).unit).trans_lt (half_lt_self hε)

#print axioms arrange
#print axioms fixed_schedule
#print axioms refining

end ADM.Quantum.TorusAtlas.Stripe

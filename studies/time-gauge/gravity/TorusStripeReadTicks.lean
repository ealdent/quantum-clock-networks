import TorusStripeReadPower

/-! # Explicit tick spacings h^b for genuine projected packets -/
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

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
variable {B : ℝ → Detector} {L : ℝ} {τ η : ℝ → ℝ} {v : ↥AntiWick.Infinite.neutral}

theorem power_schedule (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (h : Fits a s H p) (hp : SmallWave p) {b : ℝ} (hb : 0 < b) (hb' : b < 1/2)
    (F : ℕ → Finset Site) (ha : ∀ k, stripeSites ⊆ F k) :
    ∃ (n : ℝ → ℕ) (η : ℝ → ℝ), Tendsto n (𝓝[>] 0) atTop ∧
      Schedule β ρ w (input β ρ s H p) (calibration s H p)
        (fun l => sensor β ρ w (F (n l))) (fun l => l ^ b) η := by
  let η (k : ℕ) := 1 / ((k:ℝ)+1)
  have hη (k : ℕ) : 0 < η k := by unfold η; positivity
  let B (k : ℕ) := sensor β ρ w (F k)
  let x := input β ρ s H p
  let drift (k : ℕ) (l t : ℝ) :=
    ‖heisenbergOp β ρ w (B k) l t (packetState β ρ w x l t) -
      (calibration s H p:ℂ) • packetState β ρ w x l t‖
  have hl := input_localized β ρ (h.inside w)
  have hP (k : ℕ) : ∀ᶠ l in 𝓝[>] (0:ℝ),
      (∀ v : ↥AntiWick.Infinite.neutral, ‖v‖ = 1 →
        ‖((B k).dilate (atPlanck β l).unit).toProbe.residual v.val‖ ≤ l ^ b * η k) ∧
      ‖quantized β (B k) l (x l)‖ ≤ l ^ b * η k ∧
      ∀ t : ℝ, |t| * η k ≤ l ^ b → |t| < a ∧ drift k l t ≤ η k := by
    obtain ⟨P,hP,hc,_,hL⟩ := sensor_lift β ρ w (F k)
    have hn := Atom.power_noise β hL hP hb' (hη k)
    have ht := Atom.power_launch β ρ hL hc (sensor_zero β ρ w h (ha k)) hb hb' (hη k)
    obtain ⟨δ,hδ,ha',he⟩ := joint_open (P:=fun l t => drift k l t < η k)
      ((joint_sensor w h hp (ha k) hl).eventually (gt_mem_nhds (hη k))) w.pos
    filter_upwards [hn,ht,he,(Atom.vanish hb).eventually (gt_mem_nhds (mul_pos hδ (hη k)))]
      with l hn' ht' he' hy
    refine ⟨hn',ht',fun t hx => ?_⟩
    have hm := lt_of_mul_lt_mul_right (hx.trans_lt hy) (hη k).le
    exact ⟨hm.trans ha',(he' t (abs_le.mp hm.le)).le⟩
  obtain ⟨n,hn,hdiag⟩ := select_level _ hP
  have hlim : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨n,η ∘ n,hn,fun _ he => Real.rpow_pos_of_pos he _,fun _ => hη _,Atom.vanish hb,
    hlim.comp hn,hdiag.mono (fun _ e => e.1),hdiag.mono (fun _ e => e.2)⟩

theorem power_fixed (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (h : Fits a s H p) (hp : SmallWave p) (hS : stripeSites ⊆ S)
    {b : ℝ} (hb : 0 < b) (hb' : b < 1/2) :
    ∃ η, Schedule β ρ w (input β ρ s H p) (calibration s H p)
      (fun _ => sensor β ρ w S) (fun l => l ^ b) η := by
  obtain ⟨_,η,_,hq⟩ := power_schedule β ρ w h hp hb hb' (fun _ => S) (fun _ => hS)
  exact ⟨η,hq⟩

theorem power_refining (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (h : Fits a s H p) (hp : SmallWave p) {b : ℝ} (hb : 0 < b) (hb' : b < 1/2) :
    ∃ (R : ℝ → Finset Site) (η : ℝ → ℝ),
      (∀ l, stripeSites ⊆ R l) ∧ Tendsto R (𝓝[>] 0) atTop ∧
      Tendsto (fun l => ‖quantized β (sensor β ρ w (R l)) l - quantized β (clock β ρ w) l‖)
        (𝓝[>] 0) (𝓝 0) ∧
      Schedule β ρ w (input β ρ s H p) (calibration s H p)
        (fun l => sensor β ρ w (R l)) (fun l => l ^ b) η := by
  obtain ⟨F,hF⟩ := Filter.exists_seq_tendsto (atTop : Filter (Finset Site))
  let G := fun n => stripeSites ∪ F n
  have hg : ∀ n, stripeSites ⊆ G n := fun n => Finset.subset_union_left
  have hg' : Tendsto G atTop atTop :=
    tendsto_atTop_mono (fun _ => Finset.subset_union_right) hF
  obtain ⟨n,η,hn,hq⟩ := power_schedule β ρ w h hp hb hb' G hg
  refine ⟨G ∘ n,η,fun _ => hg _,hg'.comp hn,?_,hq⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [(hg'.comp hn).eventually (detector_limit β ρ w (half_pos hε))] with l hL
  rw [Real.dist_eq,sub_zero,abs_lt]
  exact ⟨(neg_lt_zero.mpr hε).trans_le (by positivity),
    (hL (atPlanck β l).unit).trans_lt (half_lt_self hε)⟩

#print axioms power_schedule
#print axioms power_fixed
#print axioms power_refining

end ADM.Quantum.TorusAtlas.Stripe

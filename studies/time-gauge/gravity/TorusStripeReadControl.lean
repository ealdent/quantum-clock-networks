import TorusStripeReadTime

/-! # Joint quantum concentration at the time origin under the full dynamics -/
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

theorem barrier_bound (D B : Detector) {M L ε m : ℝ} {v : ↥AntiWick.Infinite.neutral} (hv : ‖v‖ = 1)
    (hB : ∀ z, 0 ≤ B.value z) (hb : ∀ z, |D.value z - L| ≤ M)
    (hc : ∀ z, B.value z < 1 → |D.value z - L| ≤ ε) :
    ‖(D.dilate m).act v - (L:ℂ) • v‖ ^ 2 ≤
      M ^ 2 * Osgood.expect (B.dilate m).act v + ε ^ 2 := by
  have e := Probe.centered_bound (B.dilate m).toProbe (D.dilate m).toProbe L
    (v:=v.val) (show ‖v.val‖ ≤ 1 from hv.le) zero_lt_one (fun z => hB (m • z))
    (fun z => hb (m • z)) (fun z => hc (m • z))
  rw [div_one] at e
  exact e

/-- Even uncut continuous invariant detectors concentrate on the moving state
as time and the Planck parameter vary independently toward the origin. -/
theorem joint_probe (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (hl : Localized α ψ) {U : ℝ → Detector} {M : ℝ}
    (hc : Continuous (fun y : ℝ × Labels => (U y.1).value y.2))
    (hm : ∀ t z, |(U t).value z| ≤ M) :
    Tendsto (fun y : ℝ × ℝ =>
      ‖quantized β (U y.2) y.1 (packetState β ρ w ψ y.1 y.2) -
       ((U 0).value α:ℂ) • packetState β ρ w ψ y.1 y.2‖) launchFilter (𝓝 0) := by
  let L := (U 0).value α
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ := half_pos hε
  have he := (hc.tendsto ((0:ℝ),α)) (Metric.ball_mem_nhds _ hδ)
  rw [nhds_prod_eq] at he
  obtain ⟨V,hV,W,hW,hVW⟩ := Filter.mem_prod_iff.mp he
  obtain ⟨S,P,B,hP,hL,h0,hb,hs⟩ := Control.barrier hW
  have ht := (cylinder_launch β ρ w hl hP hL).const_mul ((2*M)^2)
  rw [h0,mul_zero] at ht
  have hm' : ∀ t z, |(U t).value z - L| ≤ 2*M := fun t z =>
    (abs_sub _ _).trans ((add_le_add (hm t z) (hm 0 α)).trans_eq (two_mul M).symm)
  have hε' : 0 < ε^2/2 := by positivity
  filter_upwards [launch_pos,launch_snd.eventually hV,ht.eventually (gt_mem_nhds hε')]
    with y hy hv ht'
  have hs' := hs (fun z => ε/2 ≤ |(U y.2).value z - L|)
    (by intro j t z hz; simpa only [(U y.2).invariant j t z] using hz)
    (by
      intro z hz
      have hw := Metric.mem_ball.mp (hVW (show (y.2,z) ∈ V ×ˢ W from ⟨hv,hz⟩))
      rw [Real.dist_eq] at hw
      exact not_le.mpr hw)
  have hne : ∀ z, B.value z < 1 → |(U y.2).value z - L| ≤ ε/2 := by
    intro z hz
    exact (lt_of_not_ge fun h => hz.ne (hs' z h)).le
  have hv' := packetState_norm (β:=β) (ρ:=ρ) (w:=w) (α:=fun _ => α) hl hy y.2
  have hbd := barrier_bound (m:=(atPlanck β y.1).unit) (U y.2) B hv' hb (hm' y.2) hne
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  exact hbd.trans_lt ((add_lt_add_of_lt_of_le ht' (le_refl ((ε/2)^2))).trans (show ε^2/2 + (ε/2)^2 < ε^2 by nlinarith))

#print axioms barrier_bound
#print axioms joint_probe

end ADM.Quantum.TorusAtlas.Stripe

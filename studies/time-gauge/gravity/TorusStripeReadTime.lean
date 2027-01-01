import TorusStripeReadGate

/-! # A time modulus at launch without a prescribed classical path -/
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

/-- Let positive Planck parameter and signed elapsed time tend to zero independently. -/
def launchFilter : Filter (ℝ × ℝ) := (𝓝[>] (0:ℝ)) ×ˢ 𝓝 (0:ℝ)

theorem launch_fst : Tendsto Prod.fst launchFilter (𝓝[>] (0:ℝ)) := tendsto_fst

theorem launch_snd : Tendsto Prod.snd launchFilter (𝓝 (0:ℝ)) := tendsto_snd

theorem launch_pos : ∀ᶠ y in launchFilter, 0 < y.1 :=
  launch_fst.eventually self_mem_nhdsWithin

theorem probe_at_zero (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (hl : Localized α ψ) (hc : Continuous D.value) :
    Tendsto (fun h => mean β ρ w ψ D h 0) (𝓝[>] 0) (𝓝 (D.value α)) := by
  have hv := quantized_limit β hl (D:=D) hc
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [self_mem_nhdsWithin,hv.eventually (gt_mem_nhds hε)] with h hh hε'
  rw [Real.dist_eq,mean_start]
  exact (expect_centered _ (hl.unit _ (show 0 < h from hh)) _).trans_lt hε'

theorem response_cap (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (hl : Localized α ψ) (hp : BddTwo P) (he : D.Lifts (embed S) P) :
    ∃ M : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, ‖quantumRate β ρ w ψ D h t‖ ≤ M := by
  let A := classicalRate β ρ w hp he
  obtain ⟨N,hN⟩ := physical_bracket β ρ w hp he
  have ht := (atPlanck_limit β).const_mul N
  rw [mul_zero] at ht
  refine ⟨1 + (A 0).cap, ?_⟩
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds zero_lt_one)] with h hh hN' t
  have hv := packetState_norm (β:=β) (ρ:=ρ) (w:=w) (α:=fun _ => α) hl
    (show 0 < h from hh) t
  have hb := Osgood.expect_le hv.le (hN _ (atPlanck_width β h) t)
  let G := quantized β (A t) h
  have hg : ‖G‖ ≤ (A 0).cap := physical_norm _ _ _
    ((A t).dilate (atPlanck β h).unit).invariant
  have hg' := G.le_of_opNorm_le hg (packetState β ρ w ψ h t)
  rw [hv,mul_one] at hg'
  have ha := expect_centered G hv 0
  rw [sub_zero,Complex.ofReal_zero,zero_smul,sub_zero] at ha
  rw [Real.norm_eq_abs]
  have hd : |quantumRate β ρ w ψ D h t - Osgood.expect G (packetState β ρ w ψ h t)| ≤ 1 :=
    hb.trans hN'.le
  exact (abs_sub_abs_le_abs_sub _ _).trans hd |> (fun hh' => sub_le_iff_le_add.mp hh' |>.trans
    (add_le_add le_rfl (ha.trans hg')))

theorem cylinder_launch (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (hl : Localized α ψ) (hp : BddTwo P) (he : D.Lifts (embed S) P) :
    Tendsto (fun y : ℝ × ℝ => mean β ρ w ψ D y.1 y.2)
      launchFilter (𝓝 (D.value α)) := by
  have hz := (probe_at_zero β ρ w hl (D:=D) (he.continuous hp)).comp launch_fst
  obtain ⟨M,hM⟩ := response_cap β ρ w hl hp he
  have ht := launch_snd.norm.const_mul M
  rw [norm_zero,mul_zero] at ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ := half_pos hε
  filter_upwards [launch_pos,launch_fst.eventually hM,ht.eventually (gt_mem_nhds hδ),
    hz.eventually (Metric.ball_mem_nhds _ hδ)] with y hy hy' he' hz'
  have hq := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (mean_rate β ρ w hl D hy t).hasDerivWithinAt)
    (fun t _ => hy' t) convex_univ (mem_univ 0) (mem_univ y.2)
  rw [sub_zero,← dist_eq_norm] at hq
  exact (dist_triangle _ (mean β ρ w ψ D y.1 0) _).trans_lt
    ((add_lt_add (hq.trans_lt he') (Metric.mem_ball.mp hz')).trans_eq (add_halves ε))

#print axioms response_cap
#print axioms cylinder_launch

end ADM.Quantum.TorusAtlas.Stripe

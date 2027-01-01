import TorusStripeReadPacket

/-! # Exact Heisenberg clock derivative on the physical Hilbert space -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 530000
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

variable {ψ : Preparation} {D : Detector} {P : Probe (Mode S)} {α : Labels}

/-- This is i [Kₜ, D]/h for every h > 0, with the complete clipped Hamiltonian. -/
def heisenbergOp (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (D : Detector) (h t : ℝ) :=
  let b := atPlanck β h
  Osgood.bracket b.hbar (clockK b ρ w t).act (quantized β D h)

/-- Mean under genuine continuum evolution from the reference scale. -/
def mean (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (ψ : Preparation) (D : Detector) (h : ℝ) :=
  average β ρ w ψ (fun _ => D) h

theorem mean_start (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (ψ : Preparation) (D : Detector) (h : ℝ) :
    mean β ρ w ψ D h 0 = expect (quantized β D h) (ψ h) := by
  rw [mean,average,packet_start]
  rfl

theorem mean_rate (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (hl : Localized α ψ) (D : Detector) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    HasDerivAt (mean β ρ w ψ D h) (quantumRate β ρ w ψ D h t) t :=
  average_derivative β ρ w ψ D (hl.unit h hh).le t

theorem mean_deriv (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (hl : Localized α ψ) (D : Detector) {h : ℝ} (hh : 0 < h) :
    deriv (mean β ρ w ψ D h) 0 = expect (heisenbergOp β ρ w D h 0) (ψ h) := by
  rw [(mean_rate β ρ w hl D hh 0).deriv,quantumRate,packet_start]
  rfl

theorem slice_cont {F : ℝ → Detector}
    (hc : Continuous (fun x : ℝ × Labels => (F x.1).value x.2)) :
    Continuous (F 0).value :=
  hc.comp (show Continuous (fun z : Labels => ((0:ℝ),z)) by fun_prop)

theorem first_order (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (hl : Localized α ψ) (hp : BddTwo P) (he : D.Lifts (embed S) P) :
    Tendsto (fun h => ‖heisenbergOp β ρ w D h 0 (ψ h) -
      (fullBracket (unitFrame β) ρ w 0 hp α : ℂ) • ψ h‖) (𝓝[>] 0) (𝓝 0) := by
  let F := classicalRate β ρ w hp he 0
  have hc : Continuous F.value :=
    slice_cont (F:=classicalRate β ρ w hp he) (fullBracket_joint (unitFrame β) ρ w hp)
  have hc' := quantized_limit β hl (D:=F) hc
  obtain ⟨M,hM⟩ := physical_bracket β ρ w hp he
  have ht := ((atPlanck_limit β).const_mul M).add hc'
  rw [mul_zero,zero_add] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hl' := hl.unit h (show 0 < h from hh)
  have hv : ‖heisenbergOp β ρ w D h 0 - quantized β F h‖ ≤ M*(atPlanck β h).hbar :=
    hM _ (atPlanck_width β h) 0
  have hq := (heisenbergOp β ρ w D h 0 - quantized β F h).le_of_opNorm_le hv (ψ h)
  rw [ContinuousLinearMap.sub_apply,hl',mul_one] at hq
  refine (norm_sub_le_norm_sub_add_norm_sub _ (quantized β F h (ψ h)) _).trans ?_
  exact add_le_add hq le_rfl

theorem sensor_rate (w : Window u a) (h : Fits a s H p) (hp : SmallWave p)
    (hS : stripeSites ⊆ S) (hl : Localized (center β ρ s H p) ψ) :
    Tendsto (fun l => ‖heisenbergOp β ρ w (sensor β ρ w S) l 0 (ψ l) -
      (calibration s H p : ℂ) • ψ l‖) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨A,hA,hc,he,hL⟩ := sensor_lift β ρ w S
  have hv := first_order β ρ w hl hA hL
  rw [cylinder_bracket β ρ w _ _ hc hA,he,initial_rate β ρ w h hp hS] at hv
  exact hv

theorem launch_limit (w : Window u a) (h : Fits a s H p) (hp : SmallWave p)
    (hS : stripeSites ⊆ S) (hl : Localized (center β ρ s H p) ψ) :
    Tendsto (fun l => deriv (mean β ρ w ψ (sensor β ρ w S) l) 0)
      (𝓝[>] 0) (𝓝 (calibration s H p)) := by
  have hv := sensor_rate w h hp hS hl
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [self_mem_nhdsWithin,hv.eventually (gt_mem_nhds hε)] with l hh hε'
  have hl' : 0 < l := hh
  rw [Real.dist_eq,mean_deriv β ρ w hl _ hl']
  exact (expect_centered _ (hl.unit _ hl') _).trans_lt hε'

#print axioms mean_rate
#print axioms sensor_rate
#print axioms launch_limit

end ADM.Quantum.TorusAtlas.Stripe

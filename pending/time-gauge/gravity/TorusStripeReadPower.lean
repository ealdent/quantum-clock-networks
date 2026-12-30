import TorusStripeReadUniform
import TorusStripeReadTail

/-! # Stripe launch errors are small at every power scale above √h -/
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

namespace Atom

theorem power_launch (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (hL : D.Lifts (embed S) P) (hc : ContDiff ℝ 2 P.value)
    (hz : D.value (center β ρ s H p) = 0)
    {b ε : ℝ} (hb : 0 < b) (hb' : b < 1/2) (hε : 0 < ε) :
    ∀ᶠ l in 𝓝[>] (0:ℝ), ‖quantized β D l (input β ρ s H p l)‖ ≤ l ^ b * ε := by
  obtain ⟨d,hd,hs⟩ := small_probe hb (half_pos hε) hL hc hz
  let C := (ε/2)^2 / (D.cap^2+1)
  have hC : 0 < C := by unfold C; positivity
  have hctrl := power_control β ρ s H p S hb' hd hC
  filter_upwards [self_mem_nhdsWithin,hctrl,hs] with l hh he ht
  have h : 0 < l := hh
  let U := {z : Labels | |D.value z| < (ε/2) * l ^ b}
  have hr := he U ht
  let E := event D _ (miss_measurable 0 ((ε/2) * l ^ b))
  let A := E.dilate (Real.sqrt l)
  have hpos (z : Labels) : 0 ≤ E.value z := by
    simp only [E,event,Set.indicator]
    split <;> norm_num
  have hf : Osgood.expect A.act (input β ρ s H p l) ≤ C*(l ^ b)^2 := by
    apply hr A.value A.measurable A.bounded A.invariant
      (fun z => hpos (Real.sqrt l • z))
    intro z hz'
    change |D.value (Real.sqrt l • z)| < (ε/2) * l ^ b at hz'
    change E.value (Real.sqrt l • z) = 0
    exact Set.indicator_of_notMem (show D.value (Real.sqrt l • z) ∉ miss 0 (ε/2 * l^b) by
      simpa [miss] using hz') (fun _ : ℝ => (1:ℝ))
  have hu : ‖input β ρ s H p l‖ = 1 := Packet.Fixed.packet_unit _ l
  have hq := barrier_bound D E (L:=0) (M:=D.cap) (ε:=ε/2*l^b) (m:=Real.sqrt l)
    hu hpos (fun z => by simpa using D.bounded z)
    (fun z ht' => by
      apply le_of_not_gt
      intro hm
      have hm' : D.value z ∈ miss 0 (ε/2*l^b) := hm.le
      simp [E,event,hm'] at ht')
  rw [Complex.ofReal_zero,zero_smul,sub_zero] at hq
  rw [quantized,atPlanck_pos β h]
  apply le_of_sq_le_sq _ (show 0 ≤ l ^ b * ε by positivity)
  refine hq.trans ((add_le_add (mul_le_mul_of_nonneg_left hf (sq_nonneg _)) le_rfl).trans ?_)
  have hm : (D.cap^2+1) * (C*(l^b)^2) = (ε/2)^2 * (l^b)^2 := by
    unfold C
    rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)]
  nlinarith [show 0 ≤ C*(l^b)^2 by positivity]

theorem power_noise (β : ScaleTT.Frame) (hL : D.Lifts (embed S) P)
    (hP : BddTwo P) {b ε : ℝ} (hb' : b < 1/2) (hε : 0 < ε) :
    ∀ᶠ l in 𝓝[>] (0:ℝ), ∀ v : ↥AntiWick.Infinite.neutral, ‖v‖ = 1 →
      ‖(D.dilate (atPlanck β l).unit).toProbe.residual v.val‖ ≤ l ^ b * ε := by
  let K := ∑ i, (hP.symbol.grad i).cap ^ 2
  have ht := (vanish (show 0 < 1-2*b by linarith)).mul_const K
  rw [zero_mul] at ht
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds (sq_pos_of_pos hε))]
    with l hh hk v hv
  have h : 0 < l := hh
  let frame := atPlanck β l
  have hy := tower_residual (F:=(hP.dilate frame.positive.le).symbol)
    (G:=(D.dilate frame.unit).toProbe) (embed S)
    (hL.dilate frame.unit) (first_dilate hP frame.positive.le) v.val
  rw [show ‖v.val‖ = 1 from hv,one_pow,mul_one] at hy
  apply le_of_sq_le_sq _ (show 0 ≤ l ^ b * ε by positivity)
  refine hy.trans ?_
  have hr : frame.unit^2 = l := by
    change frame.hbar = l
    rw [show frame = _ from atPlanck_pos β h,Packet.Chart.quantum_hbar]
  have hx : (l^b)^2 * l^(1-2*b) = l := by
    rw [sq,← Real.rpow_add h,← Real.rpow_add h,show b+b+(1-2*b) = 1 by ring,Real.rpow_one]
  have he := mul_le_mul_of_nonneg_left hk.le (sq_nonneg (l^b))
  rw [← mul_assoc,hx] at he
  rw [hr,mul_pow]
  exact he

end Atom

#print axioms Atom.power_launch
#print axioms Atom.power_noise

end ADM.Quantum.TorusAtlas.Stripe

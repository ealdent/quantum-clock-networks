import TorusStripeReadAtom
import TorusStripeReadAsymptotic

/-! # Uniform tests on shrinking finite neighborhoods of a projected stripe -/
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
open Packet.Fixed (success success_pos original unprojected_event)

/-- The powers in the projection price are dominated at every scale h^b
with b < 1/2. The test supports can vary with h. -/
theorem power_control (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (s H p : ℝ)
    (S : Finset Site) {b d C : ℝ} (hb : b < 1/2) (hd : 0 < d) (hC : 0 < C) :
    ∀ᶠ l in 𝓝[>] (0:ℝ), ∀ U : Set Labels,
      (∀ z : Labels, ‖center β ρ s H p ∘ embed S - z ∘ embed S‖ < d * l ^ b → z ∈ U) →
      Packet.Controls U l (C * (l ^ b)^2) (input β ρ s H p l) := by
  obtain ⟨A,hA,hc⟩ := cost β ρ s H p
  let n := Fintype.card (Mode stripeSites)
  let K : ℝ := 2 ^ Fintype.card (Mode S)
  have he := tail hd (show 0 < A*K by unfold K; positivity) hC hb n
  let z := center β ρ s H p
  have hs := center_summable β ρ s H p
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num),he]
    with l hl ht U hU f hf hB hi hn hz
  have hh : 0 < l := hl.1
  have hp : 0 < l^n := pow_pos hh _
  have hbound : 1 ≤ A/(l^n)*‖Ray.onto (original z hs l)‖^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,one_mul]
    exact hc l hh hl.2
  apply (Ray.prepared_le f hf hB hi hn (original z hs l)
    (div_pos hA hp).le hbound).trans
  have hq := unprojected_event hs (show 0 < d*l^b by positivity) hU hh hf hB hz
  apply (mul_le_mul_of_nonneg_left hq (div_pos hA hp).le).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  change A * (_ * K) ≤ _
  exact le_trans (by ring_nf; exact le_rfl : A * (Real.exp (-((d*l^b)^2/2)/l) * K) ≤
      A*K*Real.exp (-((d*l^b)^2/2)/l)) (ht.trans_eq (by ring))

theorem small_probe {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε)
    (hL : D.Lifts (embed S) P) (hc : ContDiff ℝ 2 P.value) (hz : D.value α = 0) :
    ∃ d > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z : Labels,
      ‖α ∘ embed S - z ∘ embed S‖ < d * h^b → |D.value z| < ε * h^b := by
  have hP : ContDiffAt ℝ 1 P.value (α ∘ embed S) :=
    (hc.of_le (by norm_num)).contDiffAt
  obtain ⟨K,V,hV,hk⟩ := hP.exists_lipschitzOnWith
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp hV
  let d := ε / ((K:ℝ)+1)
  have hd : 0 < d := by unfold d; positivity
  have he := (vanish hb).const_mul d
  rw [mul_zero] at he
  refine ⟨d,hd,?_⟩
  filter_upwards [self_mem_nhdsWithin,he.eventually (gt_mem_nhds hr)] with h hh hr' z hz'
  have ht : 0 < h := hh
  have hVz : z ∘ embed S ∈ V := hrV (by
    rw [Metric.mem_ball,dist_comm,dist_eq_norm]
    exact hz'.trans hr')
  have hv := hk.dist_le_mul _ (mem_of_mem_nhds hV) _ hVz
  rw [← hL,← hL,hz,dist_zero_left,Real.norm_eq_abs,dist_eq_norm] at hv
  refine hv.trans_lt ?_
  calc
    _ ≤ (K:ℝ) * (d * h^b) := mul_le_mul_of_nonneg_left hz'.le (by positivity)
    _ < ((K:ℝ)+1) * (d * h^b) := mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
    _ = _ := by rw [← mul_assoc,show ((K:ℝ)+1)*d = ε from
      mul_div_cancel₀ _ (by positivity)]

end Atom

#print axioms Atom.power_control
#print axioms Atom.small_probe

end ADM.Quantum.TorusAtlas.Stripe

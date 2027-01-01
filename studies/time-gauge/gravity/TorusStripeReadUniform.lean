import TorusStripeReadOutcome

/-! # Uniformly small decoding error on any fixed range of calibrated readings -/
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

/-- The detector mean in the exact probability law equals the Heisenberg signal. -/
theorem mean_as_integral (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (hl : Localized α ψ) (D : Detector) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    ∫ x, x ∂born (D.dilate (atPlanck β h).unit) (packetState β ρ w ψ h t) =
      mean β ρ w ψ D h t :=
  born_mean _ (packetState_norm (α:=fun _ => α) hl hh _)

/-- Applies both to fixed resolution and to detectors refined with h. -/
theorem Schedule.initial_rate (q : Schedule β ρ w ψ L B τ η)
    (hl : Localized α ψ) :
    Tendsto (fun h => deriv (mean β ρ w ψ (B h) h) 0) (𝓝[>] 0) (𝓝 L) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [self_mem_nhdsWithin,q.budget,q.accurate.eventually (gt_mem_nhds hε)]
    with h hh hb he
  have hv := packetState_norm (β:=β) (ρ:=ρ) (w:=w)
    (α:=fun _ => α) hl (show 0 < h from hh) 0
  rw [Real.dist_eq,(mean_rate β ρ w hl _ (show 0 < h from hh) 0).deriv]
  have ht := hb.2 0 (by rw [abs_zero,zero_mul]; exact (q.scale h hh).le)
  exact (expect_centered _ hv _).trans_lt (ht.2.trans_lt he)

theorem Schedule.uniform_miss (q : Schedule β ρ w ψ L B τ η) (hL : 0 < L)
    (hl : Localized α ψ) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    TendstoUniformlyOn (fun h x => (outcome β ρ w ψ B L τ h x).real (miss x ε))
      (fun _ => 0) (𝓝[>] 0) (Set.Icc (-R) R) := by
  have ht := q.accurate.const_mul R
  rw [mul_zero] at ht
  have he := (((q.accurate.const_mul 2).add
    (q.accurate.mul_const R)).div_const (L*ε)).pow 2
  rw [mul_zero,zero_mul,zero_add,zero_div,zero_pow (by decide : (2:ℕ) ≠ 0)] at he
  refine Metric.tendstoUniformlyOn_iff.mpr fun κ hκ => ?_
  filter_upwards [q.miss_bound hL hl hε,ht.eventually (gt_mem_nhds zero_lt_one),
    he.eventually (gt_mem_nhds hκ)] with h hb h₁ h₂ x hx
  have hx' := abs_le.mpr hx
  have hs := hb x ((mul_le_mul_of_nonneg_right hx' (q.precision h).le).trans h₁.le)
  rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg measureReal_nonneg]
  refine hs.trans_lt ((pow_le_pow_left₀ ?_ ?_ 2).trans_lt h₂)
  · have := q.precision h
    positivity
  · exact div_le_div_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hx' (q.precision h).le)) (mul_pos hL hε).le

/-- The failure probability is the expectation of an explicit physical effect. -/
theorem failure_probability (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (hl : Localized α ψ) (B : ℝ → Detector) (L : ℝ) (τ : ℝ → ℝ) {h : ℝ}
    (hh : 0 < h) (x ε : ℝ) :
    (outcome β ρ w ψ B L τ h x).real (miss x ε) =
      Osgood.expect (event (calibratedSymbol β B L τ h) _ (miss_measurable x ε)).act
        (packetState β ρ w ψ h (τ h*x)) :=
  event_probability _ (packetState_norm (α:=fun _ => α) hl hh _) _

#print axioms mean_as_integral
#print axioms Schedule.initial_rate
#print axioms Schedule.uniform_miss
#print axioms failure_probability

end ADM.Quantum.TorusAtlas.Stripe

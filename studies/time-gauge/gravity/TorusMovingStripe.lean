import TorusMovingStripeSignal
import TorusMovingRead
import TorusMovingWidth
import TorusStripe

/-! # One-shot readout of a spatially varying curvature wave -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusAtlas (Atlas Gauge Ball Coord weaken shearUnit wave)
open TorusAtlas.Clip (Window domain Slots mem_compactSet)
open Osgood
open LatticeAtlas (envelope envelope_pos)
open Real (exp sqrt)
variable {s c a T ε D C K V B t : ℝ} {u : Atlas s c}
  {d z : Input} {γ : ℝ → Input}

open AntiWick.Infinite
open AntiWick.Infinite.Packet (Labels Localized Initialized)
variable {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ψ : ℝ → ↥neutral}

open TorusAtlas TorusSpace
open Osgood.Pair
variable {H p R : ℝ} {us : Atlas s (-4*H)} {S : Finset Site}

/-- Rescale once, before observing the state. -/
def gain (F : Detector) : ℝ := 1 / (1 + |F.cap|)

theorem gain_pos (F : Detector) : 0 < gain F := by unfold gain; positivity

theorem gain_cap (F : Detector) : (F.scale (gain F)).cap ≤ 1 := by
  change |gain F| * F.cap ≤ 1
  rw [abs_of_pos (gain_pos _),gain,one_div,inv_mul_le_iff₀ (by positivity),mul_one]
  linarith [le_abs_self F.cap]

theorem stripe_continuous (w : Window us a) (β : ScaleTT.Frame)
    (ρ : TorusQuantum.Width) (S : Finset Site) :
    Continuous (Stripe.sensor β ρ w S).value := by
  obtain ⟨P,_,hc,_,hl⟩ := Stripe.sensor_lift β ρ w S
  have he : (Stripe.sensor β ρ w S).value = fun z => P.value (z ∘ embed S) :=
    funext hl
  rw [he]
  exact hc.continuous.comp (continuous_pi fun i => continuous_apply _)

namespace Segment

variable (q : Segment us a T ε γ) (h : LocalBounds us a K C) (hv : Speed us T γ V)
include q h hv

/-- Any fixed finite detector resolving the stripe frequency works on a
two-sided interval independent of the quantum scale and the initial packet. -/
theorem stripe_reads (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (hT : 0 < T) (hi : γ 0 = Stripe.data s H p)
    (hp : Stripe.SmallWave p) (hn : p ≠ 0) (hS : Stripe.stripeSites ⊆ S) :
    let A := Stripe.sensor β ρ h.window S
    let f := fun t => gain A * stripeSignal β ρ h.window S γ t
    ∃ r : ℝ, 0 < r ∧ r ≤ T ∧ StrictMonoOn f (Icc (-r) r) ∧ f 0 = 0 ∧
      ∀ R : ℝ, 0 ≤ R → R ≤ r →
        Reads h.window β ρ R γ (A.scale (gain A)) f := by
  let A := Stripe.sensor β ρ h.window S
  obtain ⟨r,hr,ht,hc,hm,hz⟩ := q.stripe_scaled h.window β ρ hT hi hp hn hS (gain_pos A)
  refine ⟨r,hr,ht,hm,hz,?_⟩
  intro R hR hRr
  have hRT := hRr.trans ht
  have hsub := Icc_subset_Icc (neg_le_neg hRr) hRr
  apply ((q.restrict hR hRT).corresponds h (hv.restrict hRT)).reads hR _
    (gain_cap A) (fun _ _ => rfl) (hc.mono hsub) (hm.mono hsub)
  exact continuous_const.mul (stripe_continuous h.window β ρ S)

end Segment
#print axioms gain_pos
#print axioms gain_cap
#print axioms stripe_continuous
#print axioms Segment.stripe_reads

end ADM.Quantum.Motion.Moving

import TorusMovingMaterial
import TorusMovingBands
import TorusMovingSkew

/-! # Classical transport estimate on the full clipped phase space -/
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

private theorem transport_price {r A A₀ A₁ E F P J : ℝ} (h₀ : E ≤ F)
    (hC : 1 ≤ C) (hJ : 1 ≤ J)
    (h₁ : |r + A₀| ≤ P * F) (h₂ : |A₁-A₀| ≤ J * E)
    (h₃ : |A-A₁| ≤ C * E) :
    |r + A| ≤ (P + J + C) * F := by
  have hj := mul_le_mul_of_nonneg_left h₀ (zero_le_one.trans hJ)
  have hc := mul_le_mul_of_nonneg_left h₀ (zero_le_one.trans hC)
  apply abs_le.mpr
  constructor <;> linarith only [hj,hc,(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2]

/-- The bracket bound with no truncation of the two labels or their charges. -/
theorem Segment.transport (q : Segment u a T ε γ) (h : LocalBounds u a K C)
    (hv : Speed u T γ V) :
    ∃ D > 0, ∃ P ≥ 0, BoundNine T D P h.window (detector u T ε γ) := by
  obtain ⟨D,hD,P,hP,hp⟩ := q.material h
  obtain ⟨B,hB,hb⟩ := q.bands h
  obtain ⟨J,hJ,hj⟩ := clip_difference h.window.pos hB hv.one
  obtain ⟨S,hS,hs⟩ := q.skew h.window B hB
  refine ⟨D,zero_lt_one.trans_le hD,P+J+S,by linarith only [hP,hJ,hS],?_⟩
  intro t ht x p
  let d := world s t h.window.pos x p
  have hd : d ∈ domain s a := TorusAtlas.Clip.domain_bound h.window.pos
    (show |s+t-s| ≤ a by rw [add_sub_cancel_left]; exact ht.trans q.interval) x p
  have hr : d.1 = s+t := rfl
  obtain ⟨hc,hsmall,hgs,hgi⟩ := hb t d ht hr hd
  have hu := (q.regular h.window).summable h.window (q.in_domain ht)
    (mem_compactSet hd) 0 0
  have hm := hj s t _ x p _ _ _ hc.pos (q.small _ ht) hu (hv.shear _ ht) (hv.wave _ ht) hgs hgi
  obtain ⟨h₀,h₁⟩ := hp t d ht hr hd
  rw [q.detector_at ht hr]
  exact transport_price h₀ hS hJ h₁ hm (hs t d x p ht hr hd hc hsmall)

#print axioms Segment.transport

end ADM.Quantum.Motion.Moving

import SliceConfidencePhysical
import SliceConfidenceUpper
import SliceConfidenceEvent
import SliceProper
import SliceConfidenceLower

/-! # Resolution and energy of a clock read from vacuum shear -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Confidence
open Hardy Shift Cell Resolve MeasureTheory Direct Mesh GroupLaw
open Quantum.Motion (Launch)
open Quantum.TorusAtlas (Atlas Gauge)
variable {α d e s c a T ε p : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State}
  (q : Launch u a j p T ε γ) (b : Gauge u) (S : Finset X) (h : ℝ) (R : Surface)

/-- A single solution, a finite detector, and the positive group orbit.
The pulled-back event depends on the queried offset t. It is built from
translations of one calibrated tag, with no per-state recalibration. -/
theorem physical_clock (hd : 0 < d) (hT : d ≤ T/2)
    (hp : 0 < α) (he : 0 < e) (he' : e ≤ 1) :
    let D := atlasBundle b (Signal.segment q) q.duration
    let g := uniform q.duration (half_pos hd)
    g.n = ⌊4*T/d⌋₊ + 1 ∧
    ∃ x : ↥(GroupLaw.domain Hardy.flow), ∃ z : Sector D S h R,
      Direct.physical D S h R z = embed x.val ∧ ‖x.val‖ = 1 ∧
      (⟪x.val,energy Hardy.flow x⟫_ℂ).re = α + 2*Real.log (4/e)/d ∧
      (∀ t : ℝ, Supported (Icc α (α + 4*Real.log (4/e)/d))
        (Gowdy.Weyl.fourier (embed (Hardy.flow t x.val)))) ∧
      Reads Hardy.flow (meter q g) x.val T d e ∧
      ∀ t : ℝ, |t| ≤ T/4 →
        1 - e ≤ Direct.weight D S h R z
          ((event_dirac (later (g.tag_measurable q) t)
            ((meter q g).good d t) D S).onPhysical h R) := by
  intro D g
  constructor
  · rw [uniform_size,show 2*T/(d/2) = 4*T/d by ring]
  obtain ⟨x,hx,hE,_,hs,hr⟩ := prepare q g hd hT hp he he'
  obtain ⟨z,hz⟩ := (Direct.physical D S h R).surjective (embed x.val)
  refine ⟨x,z,hz,hx,hE,hs,hr,?_⟩
  intro t ht
  rw [event_weight (g.tag_measurable q),hz,← intertwine]
  exact (hr t ht).trans_eq (sensor_probability g.value (g.tag_measurable q) d t (Hardy.flow t x.val))

/-- Necessary resources even with a different measurement and any
semibounded, strongly continuous time evolution. -/
theorem resources {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [Fintype ι] (D : Detector ι E)
    {U : ℝ → Pair.Op E} {v : E} {B c₀ : ℝ}
    (hu : GroupLaw U) (hl : Lower U c₀) (hv : ‖v‖ = 1)
    (hb : MeanBound U c₀ v B)
    (hd : 0 < d) (he : 0 ≤ e) (he' : e < 1) (hT : 144*d ≤ T)
    (hr : Reads U D v T d e) :
    Real.exp (-56*d*B) + (max 0 (1-2*e))^2 ≤ 1 ∧ T ≤ 4*d*Fintype.card ι := by
  refine ⟨Event.finite_tradeoff D hu hl hv hb hd he hT hr,?_⟩
  have hcov := D.interval_count (a := -(T/4)) (b := T/4) hd.le (by linarith)
    (fun t ht => ⟨U t v,lt_of_lt_of_le (by linarith) (hr t (abs_le.mpr ht))⟩)
  linarith

#print axioms physical_clock
#print axioms resources

end Confidence

end ADM.Slice

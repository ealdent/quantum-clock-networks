import SliceEventsReading
import SliceTrivialize

/-! # A comparison in the original fibers under arbitrary path-independent transport -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Events
open Pair ContinuousMeter LocalAction.Torus Endpoint.TwoSite
variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {F : Ω → Frame} {D : V → Readout Ω E} {h : ℝ}
  {x y : X} {A : Surface} {δ : Deck}
open TorusSpace (axis)
variable {b k M : ℝ} {v w : X}

theorem Tested.causal (q : Tested F D h)
    (H : SmoothFamily F) (hp : Periodic F spatial) (hh : h ≠ 0)
    (ha : horizontal b ∈ EU F spatial) :
    ∃ k : ℝ, 0 < k ∧ Cone F D b k := by
  obtain ⟨k,hk,hc⟩ := cone (E:=E) H hp ha
  obtain ⟨m,he,hw⟩ := q.marks
  exact ⟨k,hk,hc q.positive_labels hh q.paired m he hw⟩

theorem Tested.local_reading (q : Tested F D h)
    (H : SmoothFamily F) (hp : Periodic F spatial) (hh : h ≠ 0)
    (ha : horizontal b ∈ EU F spatial) (v w : X) :
    ∃ k M : ℝ, Local (reading F D v w) b k M ∧
      ∀ t, |t-b| < k → horizontal t ∈ EU F spatial := by
  obtain ⟨k,hk,hc⟩ := q.causal H hp hh ha
  exact hc.local_reading H hp ha hk v w

variable {T : Trivialize.Transport E} {G : Surface}
    {M₀ : Surface → X → Readout Ω E}

theorem transported (o : Nonempty Ω) (hc : T.Coherent (EU F spatial) M₀)
    (rp : Trivialize.Paired T (EU F spatial) F M₀ h)
    (r : Trivialize.Marks T (EU F spatial) F M₀ h) (hd : r.Diagonal)
    (hz : ∀ x, Trivialize.ZeroRegular (EU F spatial) (r.domain x 0)) :
    Tested F (T.event (EU F spatial) M₀) h :=
  ⟨o,rp.fixed hc,r.fixed hc,(r.diagonal_iff_exact hc).mp hd,r.fixed_weak hc hz⟩

theorem cross (hc : T.Coherent (EU F spatial) M₀)
    (q : Tested F (T.event (EU F spatial) M₀) h)
    (H : SmoothFamily F) (hp : Periodic F spatial) (hh : h ≠ 0)
    (ha : horizontal b ∈ EU F spatial) :
    ∃ k : ℝ, 0 < k ∧ ∀ (x y : X) (r t : ℝ),
      |r-b| < k → |t-r| < k * chord x y →
      horizontal r ∈ EU F spatial → horizontal t ∈ EU F spatial →
      ∀ {f g : C(Ω,ℝ)}, LocalAt F (jet (horizontal r) x) f →
        LocalAt F (jet (horizontal t) y) g →
        Commute ((M₀ (horizontal r) x).avg f)
          (T.across (horizontal r) (horizontal t) ((M₀ (horizontal t) y).avg g)) := by
  obtain ⟨k,hk,hc'⟩ := q.causal H hp hh ha
  exact ⟨k,hk,fun x y r t hr ht hr' ht' f g hf hg =>
    (Trivialize.Transport.event_cross_iff hc hr' ht' x y f g).mp (hc' x y r t hr ht hf hg)⟩
#print axioms Tested.causal
#print axioms Tested.local_reading
#print axioms transported
#print axioms cross

end Events

end ADM.Slice

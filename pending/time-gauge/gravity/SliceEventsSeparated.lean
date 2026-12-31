import SliceEventsCommute
import SliceEventsLimit
import SliceEventsRegular
import SliceEventsReach

/-! # Commuting metric measurements at any separated pair on one embedded lift -/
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

/-- Hold both records fixed while changing both tangent maps independently. -/
theorem Paired.normal_near (p : Paired (EU F δ) F D h)
    (H : SmoothFamily F) (hper : Periodic F δ)
    (hh : h ≠ 0) (ha : A ∈ EU F δ) (hxy : SlopeSeparated x y) :
    ∀ᶠ z in 𝓝 ((jet A x).2,(jet A y).2), ∀ μ ν : V →L[ℝ] ℝ,
      Commute ((D (A x)).avg (N F μ (A x,z.1))) ((D (A y)).avg (N F ν (A y,z.2))) := by
  let g : J × J → Jet × Jet := fun z => ((A x,z.1),(A y,z.2))
  have hg : Continuous g := by unfold g; fun_prop
  have ht : Tendsto g (𝓝 ((jet A x).2,(jet A y).2)) (𝓝 (jet A x,jet A y)) :=
    hg.tendsto _
  filter_upwards [ht.eventually (EU.reach H hper ha hxy)] with z hz μ ν
  obtain ⟨B,hB,hx,hy⟩ := hz
  have hc := p.commute_at (EU.data H hper) H hh hB hxy μ ν
  change Commute ((D (jet B x).1).avg (N F μ (jet B x)))
    ((D (jet B y).1).avg (N F ν (jet B y))) at hc
  rw [hx,hy] at hc
  exact hc

theorem Marks.separated (r : Marks (EU F δ) F D h) (H : SmoothFamily F)
    (hper : Periodic F δ) (ξ₀ : Ω) (hh : h ≠ 0) (p : Paired (EU F δ) F D h)
    (he : r.Exact) (hw : r.Weak) (ha : A ∈ EU F δ) (hxy : SlopeSeparated x y)
    {f g : C(Ω,ℝ)} (hf : LocalAt F (jet A x) f) (hg : LocalAt F (jet A y) g) :
    Commute ((D (A x)).avg f) ((D (A y)).avg g) := by
  have hs (z : X) := r.sharp_at H hper ξ₀ hh p he ha z (r.weak_EU H hper hh hw ha z)
  exact commute H (ha.1.2.2 x) (ha.1.2.2 y) (hs x) (hs y)
    (p.normal_near H hper hh ha hxy) hf hg
#print axioms Paired.normal_near
#print axioms Marks.separated

end Events

end ADM.Slice

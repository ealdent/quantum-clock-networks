import SliceEventsSeparated
import SliceConeSpan

/-! # Locality in a whole neighborhood of a horizontal slice -/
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

theorem Marks.reached (m : Marks (EU F δ) F D h) (H : SmoothFamily F)
    (hper : Periodic F δ) (ξ₀ : Ω) (hh : h ≠ 0) (p : Paired (EU F δ) F D h)
    (he : m.Exact) (hw : m.Weak) {z u : Jet} (hxy : SlopeSeparated x y)
    (hreach : ∃ B ∈ EU F δ, jet B x = z ∧ jet B y = u)
    {f g : C(Ω,ℝ)} (hf : LocalAt F z f) (hg : LocalAt F u g) :
    Commute ((D z.1).avg f) ((D u.1).avg g) := by
  obtain ⟨B,hB,rfl,rfl⟩ := hreach
  exact m.separated H hper ξ₀ hh p he hw hB hxy hf hg

/-- Spacelike test on a neighborhood of any horizontal slice. -/
def Cone (F : Ω → Frame) (D : V → Readout Ω E) (b k : ℝ) : Prop :=
  ∀ (x y : X) (r t : ℝ), |r-b| < k → |t-r| < k * chord x y →
    ∀ {f g : C(Ω,ℝ)}, LocalAt F (jet (horizontal r) x) f →
      LocalAt F (jet (horizontal t) y) g →
        Commute ((D (r,x)).avg f) ((D (t,y)).avg g)

/-- The speed constant depends only on the admissible frame family. -/
theorem cone (H : SmoothFamily F) (hper : Periodic F spatial)
    {b : ℝ} (ha : horizontal b ∈ EU F spatial) :
    ∃ k : ℝ, 0 < k ∧ ∀ {h : ℝ} {D : V → Readout Ω E},
      Nonempty Ω → h ≠ 0 → Paired (EU F spatial) F D h →
      ∀ m : Marks (EU F spatial) F D h, m.Exact → m.Weak → Cone F D b k := by
  obtain ⟨k,hk,hs⟩ := EU.cone_near H hper ha
  refine ⟨k,hk,?_⟩
  rintro h D ⟨ξ₀⟩ hh p m he hw x y r t hr ht f g hf hg
  have hxy : SlopeSeparated x y := chord_pos_iff.mp
    (pos_of_mul_pos_right ((abs_nonneg _).trans_lt ht) hk.le)
  exact m.reached H hper ξ₀ hh p he hw hxy (hs x y r t hr ht) hf hg
#print axioms Marks.reached
#print axioms cone

end Events

end ADM.Slice

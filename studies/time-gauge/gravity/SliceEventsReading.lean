import SliceEventsBound

/-! # Bounded local spacetime measurements on an interior band -/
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

/-- A spatial entry in the marked coordinates, measured in a common space. -/
def reading (F : Ω → Frame) (D : V → Readout Ω E) (v w : X) (t : ℝ) (x : X) : Op E :=
  (D (t,x)).avg (component F t x v w)

structure Local (A : ℝ → X → Op E) (b k M : ℝ) : Prop where
  speed : 0 < k
  size : 0 < M
  self : ∀ t x, IsSelfAdjoint (A t x)
  bound : ∀ t, |t-b| < k → ∀ x, ‖A t x‖ ≤ M
  commute : ∀ (x y : X) (r t : ℝ), |r-b| < k → |t-r| < k * chord x y →
    Commute (A r x) (A t y)

/-- Interior neighborhoods can shrink to fit both the locality and size bounds. -/
theorem Cone.local_reading (H : SmoothFamily F) (hp : Periodic F spatial)
    (ha : horizontal b ∈ EU F spatial) (hc : Cone F D b k) (hk : 0 < k)
    (v w : X) :
    ∃ l M : ℝ, Local (reading F D v w) b l M ∧
      ∀ t, |t-b| < l → horizontal t ∈ EU F spatial := by
  obtain ⟨d,hd,hb⟩ := band H hp ha
  obtain ⟨R,hR,hB⟩ := component_bound H hp hb v w
  have hr (t : ℝ) (h : |t-b| < min k d) : t ∈ Icc (b-d) (b+d) := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (h.trans_le (min_le_right _ _))
    constructor <;> linarith
  refine ⟨min k d,R,⟨lt_min hk hd,hR,fun t x => (D _).self _,?_,?_⟩,
    fun t ht => hb _ (hr t ht)⟩
  · exact fun t ht x => ((D _).avg_norm _).trans (hB t (hr t ht) x)
  intro x y r t h₁ h₂
  have h₃ := h₂.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (chord_nonneg _ _))
  exact hc x y r t (h₁.trans_le (min_le_left _ _)) h₃
    (component_local F r x v w) (component_local F t y v w)

/-- The three operator hypotheses at a nonzero value of h. -/
structure Tested (F : Ω → Frame) (D : V → Readout Ω E) (h : ℝ) : Prop where
  positive_labels : Nonempty Ω
  paired : Paired (EU F spatial) F D h
  marks : ∃ m : Marks (EU F spatial) F D h, m.Exact ∧ m.Weak
#print axioms Cone.local_reading

end Events

end ADM.Slice

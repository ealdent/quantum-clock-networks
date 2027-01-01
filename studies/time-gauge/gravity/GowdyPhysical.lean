import GowdyPhysicalRestricted
import GowdyPhysicalSchur

/-! # A unitary propagator on the paired residual physical sector

The ambient two-time evolution agrees with direct normalized transport
up to a single phase. In particular this applies to the orbit of the
invariant reference state and leaves its Born measure unchanged. -/
noncomputable section
namespace ADM.Gowdy.Physical
open Product Position₂
open Weyl (Time)
open scoped Topology InnerProductSpace ENNReal
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 205000

theorem state_phase (s t : Time) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (state s t).val = c • transport s t vacuumKet := by
  obtain ⟨c,hc,he⟩ := evolution_phase s t
  exact ⟨c,hc,he vacuumKet⟩

/-- Restrict a position measurement of the squared amplitudes to the
physical space itself. -/
def event {a : Set (ℕ → ℝ)} (ha : MeasurableSet a) : fixed →L[ℂ] fixed :=
  ((project (ha.preimage amplitudes_measurable)).comp fixed.subtypeL).codRestrict
    fixed (amplitudes_mem ha)

theorem event_val {a : Set (ℕ → ℝ)} (ha : MeasurableSet a) (x : fixed) :
    (event ha x).val = project (ha.preimage amplitudes_measurable) x.val := rfl

theorem event_inner {a : Set (ℕ → ℝ)} (ha : MeasurableSet a) (x y : fixed) :
    ⟪event ha x,y⟫_ℂ = ⟪x,event ha y⟫_ℂ :=
  project_inner _ x.val y.val

theorem event_idem {a : Set (ℕ → ℝ)} (ha : MeasurableSet a) (x : fixed) :
    event ha (event ha x) = event ha x :=
  Subtype.ext (project_idem _ x.val)

theorem event_inter {a b : Set (ℕ → ℝ)} (ha : MeasurableSet a) (hb : MeasurableSet b)
    (x : fixed) : event ha (event hb x) = event (ha.inter hb) x :=
  Subtype.ext (project_inter (ha.preimage amplitudes_measurable)
    (hb.preimage amplitudes_measurable) x.val)

theorem event_univ (x : fixed) : event MeasurableSet.univ x = x :=
  Subtype.ext (project_univ x.val)

theorem event_countable (a : ℕ → Set (ℕ → ℝ)) (ha : ∀ i, MeasurableSet (a i))
    (hd : Pairwise (Function.onFun Disjoint a)) (x y : fixed) :
    HasSum (fun i => ⟪x,event (ha i) y⟫_ℂ) ⟪x,event (MeasurableSet.iUnion ha) y⟫_ℂ := by
  have h := project_countable (fun i => amplitudes ⁻¹' a i)
    (fun i => (ha i).preimage amplitudes_measurable)
    (fun _ _ hij => Disjoint.preimage amplitudes (hd hij)) x.val y.val
  have he {s t : Set Config} (hs : MeasurableSet s) (ht : MeasurableSet t) (e : s = t) :
      project hs = project ht := by cases e; rfl
  rw [he _ ((MeasurableSet.iUnion ha).preimage amplitudes_measurable)
    Set.preimage_iUnion.symm] at h
  exact h

theorem event_probability {a : Set (ℕ → ℝ)} (ha : MeasurableSet a) (x : fixed) :
    (born (observe x.val)).map amplitudes a = ENNReal.ofReal (‖event ha x‖^2) := by
  rw [MeasureTheory.Measure.map_apply amplitudes_measurable ha]
  exact project_probability _ _

#print axioms state_phase
#print axioms event_inner
#print axioms event_idem
#print axioms event_inter
#print axioms event_univ
#print axioms event_countable
#print axioms event_probability
end ADM.Gowdy.Physical

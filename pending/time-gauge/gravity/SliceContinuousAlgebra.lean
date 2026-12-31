import SliceContinuousAlgebraImage
import SliceContinuousAlgebraSix
import SliceContinuousGeometrySpeed
import SliceContinuousMetric

/-! # Six directional tests for a continuous family of spatial geometries -/
noncomputable section
namespace ADM.Slice.ContinuousMeter.Readout
open Cone
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1700000

variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (D : Readout Ω E) {F : Ω → Frame} {z : Jet} {e : V}

/-- The six inverse-metric tests at one common jet. Each test is a
continuous function of the frame label in the sharp algebra. -/
def SixSharp (F : Ω → Frame) (z : Jet) : Prop :=
  z ∈ Multi.common F ∧ ∀ i j : Fin 3, i ≤ j → ∃ m : C(Ω,ℝ), m ∈ D.sharp ∧
    ∀ ω, m ω = ray i j ((F ω).up z (ray i j))

/-- Only the observable must be continuous, not the rule expressing it as
a function of the spatial metric. No common normal or injectivity is needed. -/
theorem sharp_of_six (h : D.SixSharp F z) {f : C(Ω,ℝ)}
    (hf : ∀ ω η, Lorentz.induced (F ω).g z = Lorentz.induced (F η).g z → f ω = f η) :
    f ∈ D.sharp := by
  apply D.sharp_iff_indistinguishable.mpr
  intro ω η he
  apply hf
  apply (induced_iff_six (h.1 ω) (h.1 η)).mpr
  intro i j hij
  obtain ⟨m,hm,hv⟩ := h.2 i j hij
  rw [← hv,← hv,he m hm]

theorem sharp_eq_top_of_six (h : D.SixSharp F z)
    (hinj : Function.Injective (fun ω => Lorentz.induced (F ω).g z)) : D.sharp = ⊤ := by
  apply top_unique
  intro f _
  exact D.sharp_of_six h (fun _ _ he => congrArg f (hinj he))

/-- One ordered closure identity on one common positive tilt per direction.
The tilt magnitude is allowed to depend on the direction. -/
def SixTilts (F : Ω → Frame) (z : Jet) (e : V) : Prop :=
  ∀ i j : Fin 3, i ≤ j → ∃ r : Tilt Ω, r.Realizes F z e (ray i j) ∧
    D.avg (r.f*r.g) = D.avg r.f * D.avg r.g

theorem six_sharp_of_tilts (h : D.SixTilts F z e) : D.SixSharp F z := by
  obtain ⟨_,hr,_⟩ := h 0 0 le_rfl
  refine ⟨hr.base,?_⟩
  intro i j hij
  obtain ⟨r,hreal,he⟩ := h i j hij
  refine ⟨r.m,?_,hreal.initial⟩
  by_cases hn : Nonempty Ω
  · obtain ⟨ω⟩ := hn
    exact D.mem_sharp.mpr fun p =>
      (D.metric_sharp r ((r.range ω).1.trans (r.range ω).2) he p).1
  · have hz : r.m = 0 := ContinuousMap.ext fun ω => False.elim (hn ⟨ω⟩)
    rw [hz]
    exact D.sharp.zero_mem

theorem sharp_eq_top_of_tilts (h : D.SixTilts F z e)
    (hinj : Function.Injective (fun ω => Lorentz.induced (F ω).g z)) :
    D.sharp = ⊤ :=
  D.sharp_eq_top_of_six (D.six_sharp_of_tilts h) hinj

/-- Several events may be needed. For each distinct pair of labels it
suffices to have one jet with the six tests and different ambient metrics.
Here the common initial normal comes from the realization of the tilts. -/
theorem sharp_eq_top_of_events (h : ∀ ω η : Ω, ω ≠ η →
    ∃ z : Jet, ∃ e : V, D.SixTilts F z e ∧ (F ω).g z.1 ≠ (F η).g z.1) :
    D.sharp = ⊤ := by
  apply D.sharp_of_separates
  intro ω η hne
  obtain ⟨z,e,ht,hd⟩ := h ω η hne
  obtain ⟨r,hr,_⟩ := ht 0 0 le_rfl
  obtain ⟨i,j,hij,_,hi⟩ := detect_six (hr.base ω) (hr.base η)
    ((hr.normal ω).trans (hr.normal η).symm) hd
  obtain ⟨m,hm,hv⟩ := (D.six_sharp_of_tilts ht).2 i j hij
  exact ⟨m,hm,by rw [hv,hv]; exact hi⟩

#print axioms sharp_of_six
#print axioms sharp_eq_top_of_six
#print axioms six_sharp_of_tilts
#print axioms sharp_eq_top_of_tilts
#print axioms sharp_eq_top_of_events

end ADM.Slice.ContinuousMeter.Readout

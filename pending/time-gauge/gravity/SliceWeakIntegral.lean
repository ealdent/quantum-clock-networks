import SliceWeakIntegralPatch
import SliceWeakIntegralAdjoint
import SliceWeakIntegralUniform

/-! # Quiet orbits for vectorwise measurable metric probes -/
noncomputable section
namespace ADM.Slice
open Filter Set MeasureTheory Pair
open scoped Topology Pointwise
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U Z : ℝ → Op E} {Y : Op E}
  {G : Pair.Field E} {g : ℝ → X → Block E} {A : Set ℝ}

theorem Orbit.cubic_weak (hu : GroupLaw U) (ho : Orbit U Y Z)
    (hA : 0 < volume A) (hf : ∀ s ∈ A, WeakFits G g s (Z s)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d in 𝓝 (0:ℝ), defect Y (Z d) ≤ C * |d|^3 := by
  obtain ⟨C,hc,S,_,hs,h⟩ := WeakFits.controlled_part hA hf
  exact ⟨C,hc,ho.cubic_of_part hu hc hs h⟩

theorem Orbit.quiet_weak_on (hu : GroupLaw U) (ho : Orbit U Y Z)
    (hA : 0 < volume A) (hf : ∀ s ∈ A, WeakFits G g s (Z s)) :
    GroupLaw.Quiet U Y Y := by
  obtain ⟨C,hc,h⟩ := ho.cubic_weak hu hA hf
  exact ho.quiet_of_cubic hu hc h

/-- The fit-time set need not be measurable. All represented times must
refer to common event fields and a single Hilbert trivialization. -/
theorem Orbit.quiet_weak (hu : GroupLaw U) (ho : Orbit U Y Z)
    (hf : 0 < volume {s | WeakFits G g s (Z s)}) :
    GroupLaw.Quiet U Y Y :=
  ho.quiet_weak_on hu hf (fun _ h => h)

/-- The same conclusion holds if each represented instant is covered by
one of countably many systems of event fields. -/
theorem Orbit.quiet_weak_countable {ι : Type*} [Countable ι]
    (hu : GroupLaw U) (ho : Orbit U Y Z)
    (G : ι → Pair.Field E) (g : ι → ℝ → X → Block E)
    (hA : 0 < volume A) (hf : ∀ s ∈ A, ∃ i, WeakFits (G i) (g i) s (Z s)) :
    GroupLaw.Quiet U Y Y := by
  obtain ⟨i,hi⟩ := QuietSets.some_positive hA
    (fun i => {s | WeakFits (G i) (g i) s (Z s)})
    (fun s hs => mem_iUnion.mpr (hf s hs))
  exact ho.quiet_weak hu hi


#print axioms Orbit.cubic_weak
#print axioms Orbit.quiet_weak_on
#print axioms Orbit.quiet_weak
#print axioms Orbit.quiet_weak_countable
end ADM.Slice

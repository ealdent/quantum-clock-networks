import SliceQuietOrbit
import SliceQuietExamples

/-! # Positive outer measure of geometric fit forces small back-action on the whole orbit -/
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

/-- The fixed-meter defect has a cubic upper bound on an entire
neighborhood as soon as the squared commutator has a common cubic bound
on a single set of positive outer measure. -/
theorem Orbit.cubic_of_part (hu : GroupLaw U) (ho : Orbit U Y Z)
    {C : ℝ} (hc : 0 ≤ C) (hA : 0 < volume A)
    (hp : ∀ t ∈ A, ∀ s ∈ A, defect (Z t) (Z s) ≤ C * |s-t|^3) :
    ∀ᶠ d in 𝓝 (0:ℝ), defect Y (Z d) ≤ C * |d|^3 := by
  apply QuietSets.difference_nhds hA (ho.closed_defect hu (fun d => C * |d|^3)
    (by fun_prop) (fun _ => by positivity))
  intro s hs t ht
  change defect Y (Z (s-t)) ≤ _
  rw [ho.defect_difference hu]
  exact hp t ht s hs

theorem Orbit.cubic (hu : GroupLaw U) (ho : Orbit U Y Z)
    (hA : 0 < volume A) (hf : ∀ s ∈ A, SquareFits G g s (Z s)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d in 𝓝 (0:ℝ), defect Y (Z d) ≤ C * |d|^3 := by
  obtain ⟨C,hc,S,_,hs,h⟩ := SquareFits.controlled_part hA hf
  exact ⟨C,hc,ho.cubic_of_part hu hc hs h⟩

/-- No differentiability of the orbit and no domain preservation premise. -/
theorem Orbit.quiet_of_cubic (hu : GroupLaw U) (ho : Orbit U Y Z)
    {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᶠ d in 𝓝 (0:ℝ), defect Y (Z d) ≤ C * |d|^3) :
    GroupLaw.Quiet U Y Y := by
  have hlim : Tendsto (fun d : ℝ => Real.sqrt (C * d)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,Real.sqrt_zero] using
      ((tendsto_const_nhds (x:=C)).mul
        (tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0)))).sqrt
  unfold GroupLaw.Quiet
  apply squeeze_zero' _ _ hlim
  · filter_upwards [self_mem_nhdsWithin] with d hd
    exact div_nonneg (norm_nonneg _) (le_of_lt (show 0 < d from hd))
  filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with d hd he
  have hd' : 0 < d := hd
  rw [← ho.expressed hu d]
  rw [abs_of_pos hd'] at he
  rw [Real.le_sqrt (by positivity) (by positivity),div_pow,div_le_iff₀ (by positivity)]
  exact he.trans_eq (by ring)

theorem Orbit.quiet_on (hu : GroupLaw U) (ho : Orbit U Y Z)
    (hA : 0 < volume A) (hf : ∀ s ∈ A, SquareFits G g s (Z s)) :
    GroupLaw.Quiet U Y Y := by
  obtain ⟨C,hc,h⟩ := ho.cubic hu hA hf
  exact ho.quiet_of_cubic hu hc h

/-- The fit-time set need not be measurable. All represented times must
refer to common event fields and a single Hilbert trivialization. -/
theorem Orbit.quiet (hu : GroupLaw U) (ho : Orbit U Y Z)
    (hf : 0 < volume {s | SquareFits G g s (Z s)}) :
    GroupLaw.Quiet U Y Y :=
  ho.quiet_on hu hf (fun _ h => h)

/-- The same conclusion holds if each represented instant is covered by
one of countably many systems of event fields. -/
theorem Orbit.quiet_countable {ι : Type*} [Countable ι]
    (hu : GroupLaw U) (ho : Orbit U Y Z)
    (G : ι → Pair.Field E) (g : ι → ℝ → X → Block E)
    (hA : 0 < volume A) (hf : ∀ s ∈ A, ∃ i, SquareFits (G i) (g i) s (Z s)) :
    GroupLaw.Quiet U Y Y := by
  obtain ⟨i,hi⟩ := QuietSets.some_positive hA
    (fun i => {s | SquareFits (G i) (g i) s (Z s)})
    (fun s hs => mem_iUnion.mpr (hf s hs))
  exact ho.quiet hu hi

#print axioms Orbit.cubic_of_part
#print axioms Orbit.cubic
#print axioms Orbit.quiet_of_cubic
#print axioms Orbit.quiet_on
#print axioms Orbit.quiet
#print axioms Orbit.quiet_countable
end ADM.Slice

import ShearResponse
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-! # All smooth shears cannot preserve the null sets of an ADM law -/
noncomputable section
namespace ADM.Quantum.Shear
open TorusSpace Wheeler HJ Filter MeasureTheory
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1100000

local instance : MeasurableSpace Q := VolumeLaw.cylinders

def event (K : Frequencies) (s : ℝ) : Set Q :=
  {z | Tendsto (fun j => read K j z) atTop (𝓝 s)}

theorem measurable_event (K : Frequencies) (s : ℝ) : MeasurableSet (event K s) :=
  measurableSet_tendsto (𝓝 s) (measurable_read K)

theorem disjoint_event (K : Frequencies) {s t : ℝ} (h : s ≠ t) :
    Disjoint (event K s) (event K t) :=
  Set.disjoint_left.mpr fun _ hs ht => h (tendsto_nhds_unique hs ht)

theorem translate_event (K : Frequencies) (s : ℝ) {z : Q} (hz : z ∈ event K 0) :
    pull (sparse K) s z ∈ event K s := by
  change Tendsto (fun j => read K j z) _ _ at hz
  change Tendsto (fun j => read K j (pull (sparse K) s z)) _ _
  simpa only [read_shift,zero_add] using hz.add_const s

theorem common_event (μ : Measure Q) [SFinite μ] :
    ∃ K : Frequencies, ∀ s : ℝ, ∀ᵐ z ∂μ.map (pull (sparse K) s), z ∈ event K s := by
  obtain ⟨ν,hν,hμν,_⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
  obtain ⟨K,hK⟩ := diagonal ν
  refine ⟨K,fun s => (ae_map_iff (measurable_pull _ _).aemeasurable
    (measurable_event K s)).mpr ?_⟩
  exact (Measure.ae_le_iff_absolutelyContinuous.mpr hμν) (hK.mono fun _ h => translate_event K s h)

theorem orbit_singular_sfinite (μ : Measure Q) [SFinite μ] :
    ∃ P : Profile, ∀ s t : ℝ, s ≠ t → (μ.map (pull P s)).MutuallySingular (μ.map (pull P t)) := by
  obtain ⟨K,hK⟩ := common_event μ
  refine ⟨sparse K,fun s t h => ⟨event K t,measurable_event K t,?_,?_⟩⟩
  · have he := (hK s).mono fun _ hs => Set.disjoint_left.mp (disjoint_event K h) hs
    simpa only [ae_iff,not_not] using he
  · exact ae_iff.mp (hK t)

theorem orbit_singular (μ : Measure Q) [IsProbabilityMeasure μ] :
    ∃ P : Profile, ∀ s t : ℝ, s ≠ t → (μ.map (pull P s)).MutuallySingular (μ.map (pull P t)) :=
  orbit_singular_sfinite μ

theorem no_quasi (μ : Measure Q) [SFinite μ] (hne : μ ≠ 0) :
    ∃ P : Profile, ∀ s : ℝ, s ≠ 0 → ¬ μ.map (pull P s) ≪ μ := by
  obtain ⟨P,hP⟩ := orbit_singular_sfinite μ
  refine ⟨P,fun s hs h => ?_⟩
  have e := hP s 0 hs
  have hid : pull P 0 = id := funext (pull_zero P)
  rw [hid,Measure.map_id] at e
  have z := Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular h e
  apply hne
  have hz := Measure.map_apply (μ:=μ) (measurable_pull P s) MeasurableSet.univ
  rw [z,Set.preimage_univ,Measure.coe_zero,Pi.zero_apply] at hz
  exact Measure.measure_univ_eq_zero.mp hz.symm

#print axioms measurable_event
#print axioms disjoint_event
#print axioms common_event
#print axioms orbit_singular_sfinite
#print axioms orbit_singular
#print axioms no_quasi
end ADM.Quantum.Shear

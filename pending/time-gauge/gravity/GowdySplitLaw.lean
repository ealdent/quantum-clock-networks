import GowdyMeasureEvents
import GowdyUVRadii

/-! # Regrouping a countable family of pairs into two independent towers -/
noncomputable section
namespace ADM.Gowdy.Position₂
open UV MeasureTheory Set
set_option maxHeartbeats 960000

def unzip (x : Config) : Paired := (fun n => (x n).1,fun n => (x n).2)

theorem unzip_measurable : Measurable unzip := by
  unfold unzip
  fun_prop

private def boxes : Set (Set Tower) := squareCylinders (fun _ => {s : Set ℝ | MeasurableSet s})

private theorem system : IsPiSystem boxes :=
  isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) (fun _ => (MeasurableSet.univ : MeasurableSet (univ : Set ℝ)))

private def cover (μ : Measure Tower) [IsFiniteMeasure μ] : μ.FiniteSpanningSetsIn boxes where
  set _ := univ
  set_mem _ := ⟨∅,fun _ => univ,fun _ _ => (MeasurableSet.univ : MeasurableSet (univ : Set ℝ)),by simp⟩
  finite _ := measure_lt_top _ _
  spanning := Set.iUnion_const _

private theorem widen {I K : Finset ℕ} (h : I ⊆ K) (A : ℕ → Set ℝ)
    (ha : ∀ i, MeasurableSet (A i)) :
    ∃ B : ℕ → Set ℝ, (∀ i, MeasurableSet (B i)) ∧ (I : Set ℕ).pi A = (K : Set ℕ).pi B := by
  refine ⟨fun i => if i ∈ I then A i else univ,fun i => ?_,?_⟩
  · dsimp only
    split
    · exact ha i
    · exact .univ
  ext x
  constructor
  · intro hx i hi
    by_cases hu : i ∈ I
    · simpa [hu] using hx i hu
    · simp [hu]
  · intro hx i hi
    simpa [show i ∈ I from hi] using hx i (h hi)

variable (μ ν : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]

private theorem unzip_box (K : Finset ℕ) (A B : ℕ → Set ℝ)
    (ha : ∀ i, MeasurableSet (A i)) (hb : ∀ i, MeasurableSet (B i)) :
    ((Measure.infinitePi fun i => (μ i).prod (ν i)).map unzip)
      ((K : Set ℕ).pi A ×ˢ (K : Set ℕ).pi B) =
      (Measure.infinitePi μ) ((K : Set ℕ).pi A) * (Measure.infinitePi ν) ((K : Set ℕ).pi B) := by
  have hm := MeasurableSet.pi K.countable_toSet (fun i _ => ha i)
  have hn := MeasurableSet.pi K.countable_toSet (fun i _ => hb i)
  have he : unzip ⁻¹' ((K : Set ℕ).pi A ×ˢ (K : Set ℕ).pi B) =
      (K : Set ℕ).pi (fun i => A i ×ˢ B i) := by
    ext x
    exact ⟨fun h i hi => ⟨h.1 i hi,h.2 i hi⟩,fun h =>
      ⟨fun i hi => (h i hi).1,fun i hi => (h i hi).2⟩⟩
  rw [Measure.map_apply unzip_measurable (hm.prod hn),he,
    Measure.infinitePi_pi _ (fun i _ => (ha i).prod (hb i)),
    Measure.infinitePi_pi _ (fun i _ => ha i),Measure.infinitePi_pi _ (fun i _ => hb i)]
  simp only [Measure.prod_prod,Finset.prod_mul_distrib]

theorem unzip_law :
    (Measure.infinitePi (fun i => (μ i).prod (ν i))).map unzip =
      (Measure.infinitePi μ).prod (Measure.infinitePi ν) := by
  symm
  refine Measure.prod_eq_generateFrom generateFrom_squareCylinders generateFrom_squareCylinders
    system system (cover _) (cover _) ?_
  rintro _ ⟨I,A,hA,rfl⟩ _ ⟨J,B,hB,rfl⟩
  obtain ⟨C,hc,he⟩ := widen (show I ⊆ I ∪ J from Finset.subset_union_left) A
    (fun i => hA i (mem_univ _))
  obtain ⟨D,hd,hf⟩ := widen (show J ⊆ I ∪ J from Finset.subset_union_right) B
    (fun i => hB i (mem_univ _))
  rw [he,hf]
  exact unzip_box μ ν _ _ _ hc hd

#print axioms unzip_measurable
#print axioms unzip_law
end ADM.Gowdy.Position₂

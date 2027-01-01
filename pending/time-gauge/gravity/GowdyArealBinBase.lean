import GowdyArealReadoutBound

/-! # Finite Borel bins for the real-valued clock estimate

Clamp the estimate to a compact interval containing all target times,
then round down on a uniform grid with spacing δ/2. The alphabet is
independent of the boost, the elapsed time and the input state.
-/
noncomputable section
namespace ADM.Gowdy.ArealBin
open Real Filter MeasureTheory Set ArealHilbert ArealNested ArealReadout
open scoped Topology ENNReal
set_option maxHeartbeats 760000
set_option maxRecDepth 2600

variable {T δ η : ℝ}

def clip (T t : ℝ) := max (min t T) (-T)

def rounded (δ t : ℝ) := δ/2 * (⌊t/(δ/2)⌋ : ℝ)

def reading (a B T δ q : ℝ) := rounded δ (clip T (estimate a B q))

def alphabet (T δ : ℝ) : Finset ℝ :=
  (Finset.Icc ⌊(-T)/(δ/2)⌋ ⌊T/(δ/2)⌋).image (fun i : ℤ => δ/2 * (i : ℝ))

def bin (a B T δ r : ℝ) := {q : ℝ | reading a B T δ q = r}

theorem alphabet_card (T : ℝ) (hδ : 0 < δ) :
    (alphabet T δ).card = (⌊T/(δ/2)⌋ + 1 - ⌊(-T)/(δ/2)⌋).toNat := by
  have hi : Function.Injective (fun i : ℤ => δ/2 * (i : ℝ)) := by
    intro i j h
    exact Int.cast_injective (mul_left_cancel₀ (half_pos hδ).ne' h)
  rw [alphabet, Finset.card_image_of_injective _ hi, Int.card_Icc]

theorem measurable_reading (a B T δ : ℝ) : Measurable (reading a B T δ) := by
  have hf : Measurable (Int.floor : ℝ → ℤ) := Int.floor_mono.measurable
  have hc : Continuous (fun q => clip T (estimate a B q) / (δ/2)) := by
    unfold clip estimate
    fun_prop
  exact measurable_const.mul ((measurable_of_countable (fun i : ℤ => (i:ℝ))).comp
    (hf.comp hc.measurable))

theorem bin_measurable (a B T δ r : ℝ) : MeasurableSet (bin a B T δ r) :=
  measurableSet_eq_fun (measurable_reading _ _ _ _) measurable_const

theorem bad_measurable (a b B T δ : ℝ) :
    MeasurableSet {q | δ ≤ |reading a B T δ q - b|} :=
  measurableSet_le measurable_const (continuous_abs.measurable.comp
    ((measurable_reading _ _ _ _).sub measurable_const))

theorem reading_mem (hT : 0 ≤ T) (hδ : 0 < δ) (a B q : ℝ) :
    reading a B T δ q ∈ alphabet T δ := by
  have hlo : -T ≤ clip T (estimate a B q) := le_max_right _ _
  have hhi : clip T (estimate a B q) ≤ T :=
    max_le (min_le_right _ _) (neg_le_self hT)
  refine Finset.mem_image.mpr ⟨⌊clip T (estimate a B q)/(δ/2)⌋, ?_, rfl⟩
  exact Finset.mem_Icc.mpr
    ⟨Int.floor_mono (div_le_div_of_nonneg_right hlo (half_pos hδ).le),
     Int.floor_mono (div_le_div_of_nonneg_right hhi (half_pos hδ).le)⟩

theorem finite_readings (hT : 0 ≤ T) (hδ : 0 < δ) (a B : ℝ) :
    (range (reading a B T δ)).Finite := by
  refine (alphabet T δ).finite_toSet.subset ?_
  rintro _ ⟨q,rfl⟩
  exact reading_mem hT hδ a B q

theorem bins_disjoint (a B T δ : ℝ) (s : Finset ℝ) :
    (s : Set ℝ).PairwiseDisjoint (bin a B T δ) := by
  rw [pairwiseDisjoint_iff]
  rintro r _ u _ ⟨q, hr, hu⟩
  exact Eq.trans (Eq.symm hr) hu

theorem bins_cover (hT : 0 ≤ T) (hδ : 0 < δ) (a B : ℝ) :
    (⋃ r ∈ alphabet T δ, bin a B T δ r) = univ := by
  apply eq_univ_of_forall
  intro q
  exact mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨reading_mem hT hδ a B q, rfl⟩⟩

theorem clip_error {b : ℝ} (hb : |b| ≤ T) (t : ℝ) :
    |clip T t - b| ≤ |t-b| := by
  have hl : LipschitzWith 1 (clip T) :=
    (LipschitzWith.id.min_const T).max_const (-T)
  have he : clip T b = b := by
    rw [clip, min_eq_left (abs_le.mp hb).2, max_eq_left (abs_le.mp hb).1]
  simpa only [Real.dist_eq, he, NNReal.coe_one, one_mul] using hl.dist_le_mul t b

theorem rounded_error (hδ : 0 < δ) (t : ℝ) : |rounded δ t - t| < δ/2 := by
  have h := half_pos hδ
  have hlo := (le_div_iff₀ h).mp (Int.floor_le (t/(δ/2)))
  have hhi := (div_lt_iff₀ h).mp (Int.lt_floor_add_one (t/(δ/2)))
  rw [rounded, abs_lt]
  constructor <;> linarith

theorem bad_subset (hδ : 0 < δ) {b : ℝ} (hb : |b| ≤ T) (a B : ℝ) :
    {q | δ ≤ |reading a B T δ q - b|} ⊆
      {q | δ/2 ≤ |estimate a B q - b|} := by
  intro q h
  change δ ≤ |rounded δ (clip T (estimate a B q)) - b| at h
  change δ/2 ≤ |estimate a B q - b|
  have he := h.trans (abs_sub_le _ (clip T (estimate a B q)) _)
  linarith only [he, rounded_error hδ (clip T (estimate a B q)), clip_error hb (estimate a B q)]

theorem bin_mass (hT : 0 ≤ T) (hδ : 0 < δ) (a B : ℝ) (μ : Measure ℝ) :
    ∑ r ∈ alphabet T δ, μ (bin a B T δ r) = μ univ := by
  rw [← measure_biUnion_finset (bins_disjoint a B T δ _)
    (fun r _ => bin_measurable _ _ _ _ r), bins_cover hT hδ]

theorem error_mass (hT : 0 ≤ T) (hδ : 0 < δ) (a b B : ℝ) (μ : Measure ℝ) :
    ∑ r ∈ (alphabet T δ).filter (fun r => δ ≤ |r-b|), μ (bin a B T δ r) =
      μ {q | δ ≤ |reading a B T δ q - b|} := by
  rw [← measure_biUnion_finset (bins_disjoint a B T δ _)
    (fun r _ => bin_measurable _ _ _ _ r)]
  congr 1
  ext q
  simp only [mem_iUnion, Finset.mem_filter, bin, mem_setOf_eq]
  constructor
  · rintro ⟨r, ⟨_, hr⟩, hq⟩
    rwa [hq]
  exact fun h => ⟨_, ⟨reading_mem hT hδ a B q, h⟩, rfl⟩

#print axioms clip
#print axioms rounded
#print axioms reading
#print axioms alphabet
#print axioms bin
#print axioms alphabet_card
#print axioms measurable_reading
#print axioms bin_measurable
#print axioms bad_measurable
#print axioms reading_mem
#print axioms finite_readings
#print axioms bins_disjoint
#print axioms bins_cover
#print axioms clip_error
#print axioms rounded_error
#print axioms bad_subset
#print axioms bin_mass
#print axioms error_mass

end ADM.Gowdy.ArealBin

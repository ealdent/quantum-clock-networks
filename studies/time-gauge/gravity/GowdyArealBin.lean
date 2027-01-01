import GowdyArealBinBase

/-! # One finite-outcome experiment on compact sets of times and joint inputs

The same alphabet works for every sufficiently large boost. At a fixed
boost the Borel partition is independent of the time being measured and
of the input state. For two separated sets one threshold suffices.
-/
noncomputable section
namespace ADM.Gowdy.ArealBin
open Real Filter MeasureTheory Set ArealHilbert ArealNested ArealReadout
open scoped Topology ENNReal
set_option synthInstance.maxSize 3200
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 850000
set_option maxRecDepth 2600

variable {T δ η : ℝ}

section Abstract
variable {α : Type} (μ : ℝ → ℝ → α → Measure ℝ) (a : ℝ) {I J : Set ℝ} {C : Set α}

/-- Accuracy guarantee for a raw real-valued observation on a fixed set of inputs. -/
def Accurate (I : Set ℝ) (C : Set α) (η : ℝ) :=
    ∀ δ : ℝ, 0 < δ → ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ B ≥ B₀, ∀ b ∈ I, ∀ x ∈ C,
      μ b B x {q | δ ≤ |estimate a B q - b|} < ENNReal.ofReal η

theorem time_bound (hI : IsCompact I) : ∃ T : ℝ, 0 < T ∧ ∀ b ∈ I, |b| ≤ T := by
  obtain ⟨R,hR⟩ := hI.exists_bound_of_continuousOn continuous_id.continuousOn
  refine ⟨max R 1, zero_lt_one.trans_le (le_max_right _ _), fun b hb => ?_⟩
  simpa only [id_eq, Real.norm_eq_abs] using (hR b hb).trans (le_max_left R 1)

/-- The time bound can be fixed in advance. The threshold boost may
depend on the compact state family, the time set and both tolerances. -/
theorem Accurate.uniform_at (hT : ∀ b ∈ I, |b| ≤ T)
    (hC : Accurate μ a I C η) (hδ : 0 < δ) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ B ≥ B₀, ∀ b ∈ I, ∀ x ∈ C,
      μ b B x
        {q | δ ≤ |reading a B T δ q - b|} < ENNReal.ofReal η := by
  obtain ⟨B₀, hp, hc⟩ := hC _ (half_pos hδ)
  refine ⟨B₀, hp, fun B hB b hb x hx => ?_⟩
  exact lt_of_le_of_lt (measure_mono (bad_subset hδ (hT b hb) a B)) (hc B hB b hb x hx)

theorem Accurate.uniform_clock (hI : IsCompact I) (hC : Accurate μ a I C η) (hδ : 0 < δ) :
    ∃ S : Finset ℝ, ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ B ≥ B₀, ∃ f : ℝ → ℝ,
      Measurable f ∧ (∀ q, f q ∈ S) ∧ ∀ b ∈ I, ∀ x ∈ C,
        μ b B x
          {q | δ ≤ |f q - b|} < ENNReal.ofReal η := by
  obtain ⟨T, hT, ht⟩ := time_bound hI
  obtain ⟨B₀, hp, hc⟩ := Accurate.uniform_at μ a ht hC hδ
  exact ⟨alphabet T δ, B₀, hp, fun B hB => ⟨reading a B T δ, measurable_reading _ _ _ _,
    reading_mem hT.le hδ a B, hc B hB⟩⟩

/-- An explicit finite sum over just those labels which fail the accuracy test. -/
theorem Accurate.uniform_bins (hI : IsCompact I) (hC : Accurate μ a I C η) (hδ : 0 < δ) :
    ∃ T : ℝ, 0 < T ∧ ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ B ≥ B₀, ∀ b ∈ I, ∀ x ∈ C,
      ∑ r ∈ (alphabet T δ).filter (fun r => δ ≤ |r-b|),
        μ b B x (bin a B T δ r) < ENNReal.ofReal η := by
  obtain ⟨T, hT, ht⟩ := time_bound hI
  obtain ⟨B₀, hp, hc⟩ := Accurate.uniform_at μ a ht hC hδ
  refine ⟨T, hT, B₀, hp, fun B hB b hb x hx => ?_⟩
  rw [error_mass hT.le hδ]
  exact hc B hB b hb x hx

/-- Decide between strictly ordered compact sets by comparing the raw
output q with B*(t-a), using a single midpoint t and the same boost. -/
theorem Accurate.threshold (hI : IsCompact I) (hJ : IsCompact J) (hi : I.Nonempty) (hj : J.Nonempty)
    (hsep : ∀ b ∈ I, ∀ c ∈ J, b < c) (hC : Accurate μ a (I ∪ J) C η) :
    ∃ t : ℝ, (∀ b ∈ I, b < t) ∧ (∀ c ∈ J, t < c) ∧
      ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ B ≥ B₀,
        (∀ b ∈ I, ∀ x ∈ C, μ b B x
          (Ici (B*(t-a))) < ENNReal.ofReal η) ∧
        (∀ c ∈ J, ∀ x ∈ C, μ c B x
          (Iio (B*(t-a))) < ENNReal.ofReal η) := by
  obtain ⟨u, hu⟩ := hI.exists_isGreatest hi
  obtain ⟨v, hv⟩ := hJ.exists_isLeast hj
  have huv := hsep u hu.1 v hv.1
  let t := (u+v)/2
  let r := (v-u)/2
  have hr : 0 < r := half_pos (sub_pos.mpr huv)
  obtain ⟨B₀, hp, hc⟩ := hC r hr
  refine ⟨t, fun b hb => (hu.2 hb).trans_lt (by unfold t; linarith only [huv]),
    fun c h => lt_of_lt_of_le (by unfold t; linarith only [huv]) (hv.2 h), B₀, hp, ?_⟩
  intro B hB
  have hpos := hp.trans_le hB
  constructor
  · intro b hb x hx
    refine lt_of_le_of_lt (measure_mono ?_) (hc B hB b (Or.inl hb) x hx)
    intro q hq
    change B*(t-a) ≤ q at hq
    have hq' : t-a ≤ q/B := (le_div_iff₀ hpos).mpr (by rw [mul_comm]; exact hq)
    change r ≤ |estimate a B q - b|
    refine le_trans ?_ (le_abs_self _)
    unfold r estimate
    unfold t at hq'
    linarith only [hq', hu.2 hb]
  intro c h x hx
  refine lt_of_le_of_lt (measure_mono ?_) (hc B hB c (Or.inr h) x hx)
  intro q hq
  change q < B*(t-a) at hq
  have hq' : q/B < t-a := (div_lt_iff₀ hpos).mpr (by rw [mul_comm]; exact hq)
  change r ≤ |estimate a B q - c|
  refine le_trans ?_ (neg_le_abs _)
  unfold r estimate
  unfold t at hq'
  linarith only [hq', hv.2 h]

end Abstract

variable (e : Sign) (a : ℝ) {I J : Set ℝ} {C : Set Full}

/-- The law of the joint boosted clock. -/
def experiment (b B : ℝ) (x : Full) : Measure ℝ :=
  law (output (dynamics e) a b (boost e B x))

theorem accurate (hI : IsCompact I) (hC : IsCompact C) (hη : 0 < η) :
    Accurate (experiment e a) a I C η :=
  fun _ hδ => ArealReadout.uniform_clock e a hI hC hδ hη

/-- The time bound can be fixed in advance. The threshold boost may
depend on the compact state family, the time set and both tolerances. -/
theorem uniform_at (hI : IsCompact I) (hT : ∀ b ∈ I, |b| ≤ T)
    (hC : IsCompact C) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ B ≥ B₀, ∀ b ∈ I, ∀ x ∈ C,
      experiment e a b B x
        {q | δ ≤ |reading a B T δ q - b|} < ENNReal.ofReal η :=
  Accurate.uniform_at (experiment e a) a hT (accurate e a hI hC hη) hδ

theorem uniform_clock (hI : IsCompact I) (hC : IsCompact C) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ S : Finset ℝ, ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ B ≥ B₀, ∃ f : ℝ → ℝ,
      Measurable f ∧ (∀ q, f q ∈ S) ∧ ∀ b ∈ I, ∀ x ∈ C,
        experiment e a b B x
          {q | δ ≤ |f q - b|} < ENNReal.ofReal η :=
  Accurate.uniform_clock (experiment e a) a hI (accurate e a hI hC hη) hδ

/-- An explicit finite sum over just those labels which fail the accuracy test. -/
theorem uniform_bins (hI : IsCompact I) (hC : IsCompact C) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ T : ℝ, 0 < T ∧ ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ B ≥ B₀, ∀ b ∈ I, ∀ x ∈ C,
      ∑ r ∈ (alphabet T δ).filter (fun r => δ ≤ |r-b|),
        experiment e a b B x (bin a B T δ r) < ENNReal.ofReal η :=
  Accurate.uniform_bins (experiment e a) a hI (accurate e a hI hC hη) hδ

/-- Decide between strictly ordered compact sets by comparing the raw
output q with B*(t-a), using a single midpoint t and the same boost. -/
theorem threshold (hI : IsCompact I) (hJ : IsCompact J) (hi : I.Nonempty) (hj : J.Nonempty)
    (hsep : ∀ b ∈ I, ∀ c ∈ J, b < c) (hC : IsCompact C) (hη : 0 < η) :
    ∃ t : ℝ, (∀ b ∈ I, b < t) ∧ (∀ c ∈ J, t < c) ∧
      ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ B ≥ B₀,
        (∀ b ∈ I, ∀ x ∈ C, experiment e a b B x
          (Ici (B*(t-a))) < ENNReal.ofReal η) ∧
        (∀ c ∈ J, ∀ x ∈ C, experiment e a c B x
          (Iio (B*(t-a))) < ENNReal.ofReal η) :=
  Accurate.threshold (experiment e a) a hI hJ hi hj hsep (accurate e a (hI.union hJ) hC hη)

theorem normalized (hT : 0 ≤ T) (hδ : 0 < δ) (b B : ℝ) {x : Full} (hx : ‖x‖ = 1) :
    ∑ r ∈ alphabet T δ, experiment e a b B x (bin a B T δ r) = 1 :=
  (bin_mass hT hδ a B (experiment e a b B x)).trans (readout_probability e a b B hx).measure_univ

#print axioms Accurate
#print axioms time_bound
#print axioms Accurate.uniform_at
#print axioms Accurate.uniform_clock
#print axioms Accurate.uniform_bins
#print axioms Accurate.threshold
#print axioms experiment
#print axioms accurate
#print axioms uniform_at
#print axioms uniform_clock
#print axioms uniform_bins
#print axioms normalized
#print axioms threshold

end ADM.Gowdy.ArealBin

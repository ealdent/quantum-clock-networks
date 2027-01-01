import GowdyArealReadoutLaw

/-! # Time estimates for a compact family of initial states -/
noncomputable section
namespace ADM.Gowdy.ArealReadout
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory ArealHilbert ArealFree ArealNested
open ArealMass (M)
open Physical (fixed)
open Real
open scoped InnerProductSpace ENNReal
variable (e : Sign)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def estimate (a B q : ℝ) := a + q/B

theorem bad_measurable (a b B δ : ℝ) :
    MeasurableSet {q : ℝ | δ ≤ |estimate a B q - b|} := by
  unfold estimate
  exact measurableSet_le measurable_const (by fun_prop)

theorem strip {a b B δ W : ℝ} (hB : 0 < B) (hw : W ≤ δ * B) :
    (fun q : ℝ => q + (b-a)*B) ⁻¹' {q : ℝ | δ ≤ |estimate a B q - b|} ⊆
      {q : ℝ | W ≤ |q|} := by
  intro q h
  change δ ≤ |estimate a B (q + (b-a)*B) - b| at h
  have hh : estimate a B (q + (b-a)*B) - b = q / B := by
    unfold estimate
    field_simp
    ring
  rw [hh,abs_div,abs_of_pos hB] at h
  exact hw.trans ((le_div_iff₀ hB).mp h)

theorem compact_images (D : Dynamics (Kin (Kin E))) (a : ℝ)
    {I : Set ℝ} (hI : IsCompact I) {C : Set (Kin (Kin E))} (hC : IsCompact C) :
    IsCompact ((fun z : ℝ × Kin (Kin E) => output D a z.1 z.2) '' (I ×ˢ C)) := by
  have h : Continuous (fun z : ℝ × Kin (Kin E) => (a,z)) :=
    continuous_const.prodMk continuous_id
  exact (hI.prod hC).image ((position (E := E)).continuous.comp (D.joint.comp h))

omit [CompleteSpace E] in
theorem bound {x y : Kin (Kin E)} {a b B δ W η : ℝ}
    (hl : law y = (law x).map (fun q : ℝ => q+(b-a)*B))
    (hB : 0 < B) (hw : W ≤ δ * B)
    (ht : ‖event (ArealWindow.lastEvent W) x‖ < √η) :
    law y {q | δ ≤ |estimate a B q - b|} < ENNReal.ofReal η := by
  rw [hl,Measure.map_apply (by fun_prop) (bad_measurable a b B δ)]
  refine lt_of_le_of_lt (measure_mono (strip hB hw)) ?_
  rw [law_apply (ArealWindow.lastEvent W)]
  have hp := Real.sqrt_pos.mp (lt_of_le_of_lt (norm_nonneg _) ht)
  exact (ENNReal.ofReal_lt_ofReal_iff hp).mpr ((Real.lt_sqrt (norm_nonneg _)).mp ht)

/-- One fixed experiment works over the whole time interval and compact
family of joint input states. No spectral gap or factorization is assumed. -/
theorem uniform_bound (D : Dynamics (Kin (Kin E))) (a : ℝ)
    (hl : ∀ b B : ℝ, ∀ x : Kin (Kin E), law (output D a b (boost e B x)) =
      (law (output D a b x)).map (fun q : ℝ => q + (b-a)*B)) {I : Set ℝ} (hI : IsCompact I)
    {C : Set (Kin (Kin E))} (hC : IsCompact C) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ B ≥ B₀, ∀ b ∈ I, ∀ x ∈ C,
      law (output D a b (boost e B x))
        {q | δ ≤ |estimate a B q - b|} < ENNReal.ofReal η := by
  obtain ⟨W,hW,ht⟩ := compact_tail (compact_images D a hI hC)
    (Real.sqrt_pos.mpr hη)
  refine ⟨W/δ,div_pos hW hδ,?_⟩
  intro B hb b hbi x hxc
  have hw := (div_le_iff₀ hδ).mp hb
  rw [mul_comm B] at hw
  exact bound (hl b B x) ((div_pos hW hδ).trans_le hb) hw
    (ht _ ⟨(b,x),⟨hbi,hxc⟩,rfl⟩)

theorem uniform_clock (a : ℝ) {I : Set ℝ} (hI : IsCompact I)
    {C : Set Full} (hC : IsCompact C) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ B ≥ B₀, ∀ b ∈ I, ∀ x ∈ C,
      law (output (dynamics e) a b (boost e B x))
        {q | δ ≤ |estimate a B q - b|} < ENNReal.ofReal η :=
  uniform_bound e (dynamics e) a (law_shift e a) hI hC hδ hη

#print axioms bad_measurable
#print axioms strip
#print axioms compact_images
#print axioms bound
#print axioms uniform_bound
#print axioms uniform_clock

end ADM.Gowdy.ArealReadout

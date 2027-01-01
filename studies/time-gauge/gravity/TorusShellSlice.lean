import TorusShellPlanar

/-! # Conditional Gaussian replacement of one arbitrary coordinate -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Shell
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


open Function

variable {ι : Type} [DecidableEq ι]

theorem resample (i : ι) :
    MeasurePreserving (fun p : (ι → ℂ) × ℂ => update p.1 i p.2)
      ((law ι).prod plane) (law ι) := by
  refine ⟨measurable_update',Measure.eq_infinitePi _ ?_⟩
  intro s t ht
  rw [Measure.map_apply measurable_update' (MeasurableSet.pi s.countable_toSet ht)]
  by_cases hi : i ∈ s
  · have eq : (fun p : (ι → ℂ) × ℂ => update p.1 i p.2) ⁻¹' ((s:Set ι).pi t) =
        ((↑(s.erase i) : Set ι).pi t) ×ˢ t i := by
      ext ⟨x,z⟩
      constructor
      · intro h
        change ∀ j ∈ (s : Set ι), update x i z j ∈ t j at h
        refine ⟨fun j hj => ?_,by simpa using h i hi⟩
        obtain ⟨hne,hjs⟩ := Finset.mem_erase.mp hj
        simpa [update_of_ne hne] using h j hjs
      · rintro ⟨h,hz⟩ j hj
        by_cases hji : j = i
        · subst j
          simpa using hz
        change update x i z j ∈ t j
        rw [update_of_ne hji]
        exact h j (Finset.mem_erase.mpr ⟨hji,hj⟩)
    rw [eq,Measure.prod_prod,law,Measure.infinitePi_pi _ (fun j hj => ht j
      (Finset.mem_of_mem_erase hj))]
    exact Finset.prod_erase_mul s (fun j => plane (t j)) hi
  have eq : (fun p : (ι → ℂ) × ℂ => update p.1 i p.2) ⁻¹' ((s:Set ι).pi t) =
      ((s:Set ι).pi t) ×ˢ univ := by
    ext ⟨x,z⟩
    have hj (j) (h : j ∈ (s : Set ι)) : j ≠ i := by rintro rfl; exact hi h
    constructor
    · intro h
      change ∀ j ∈ (s:Set ι), update x i z j ∈ t j at h
      exact ⟨fun j hjs => by simpa [update_of_ne (hj j hjs)] using h j hjs,mem_univ _⟩
    · rintro ⟨h,_⟩ j hjs
      change update x i z j ∈ t j
      rw [update_of_ne (hj j hjs)]
      exact h j hjs
  rw [eq,Measure.prod_prod,law,Measure.infinitePi_pi _ ht,measure_univ,mul_one]

theorem resample_integral (i : ι) {f : (ι → ℂ) → ℝ} (hf : Integrable f (law ι)) :
    (∫ y, f y ∂law ι) = ∫ y, (∫ z, f (update y i z) ∂plane) ∂law ι := by
  have h := integral_map (resample i).measurable.aemeasurable
    (show AEStronglyMeasurable f _ from (resample i).map_eq.symm ▸ hf.aestronglyMeasurable)
  rw [(resample i).map_eq] at h
  exact h.trans (integral_prod _ ((resample i).integrable_comp_of_integrable hf))

#print axioms resample_integral


def tube (i : ι) (c : (ι → ℂ) → ℂ) (r : ℝ) : Set (ι → ℂ) :=
  {y | y i ∈ Metric.closedBall (c y) r}

omit [DecidableEq ι] in
theorem tube_meas (i : ι) {c : (ι → ℂ) → ℂ} (hc : Measurable c) (r : ℝ) :
    MeasurableSet (tube i c r) := by
  simp only [tube,Metric.mem_closedBall]
  exact measurableSet_le ((measurable_pi_apply i).dist hc) measurable_const

def SlicePoly (g : (ι → ℂ) → ℝ) : Prop := ∀ i y, ∃ P : Polynomial ℂ,
  ∀ z : ℂ, g (update y i z) = ‖P.eval z‖^2

/-- The center may depend on the spectator modes. The box of other tests
may involve arbitrary dependencies among those same spectators. -/
theorem slice (i : ι) {E : Set (ι → ℂ)} (he : MeasurableSet E)
    (he' : ∀ y z, update y i z ∈ E ↔ y ∈ E)
    {c : (ι → ℂ) → ℂ} (hc : Measurable c) (hc' : ∀ y z, c (update y i z) = c y)
    {r : ℝ} (hr : 0 ≤ r) {g : (ι → ℂ) → ℝ} (hg : Integrable g (law ι)) (hp : SlicePoly g) :
    (∫ y in E ∩ tube i c r, g y ∂law ι) ≤
      (1 - Real.exp (-r^2)) * ∫ y in E, g y ∂law ι := by
  have het := he.inter (tube_meas i hc r)
  rw [← integral_indicator het,← integral_indicator he,
    resample_integral i (hg.indicator het),resample_integral i (hg.indicator he),
    ← integral_const_mul]
  refine integral_mono_ae ((resample i).integrable_comp_of_integrable
    (hg.indicator het)).integral_prod_left (((resample i).integrable_comp_of_integrable
      (hg.indicator he)).integral_prod_left.const_mul _) ?_
  filter_upwards [((resample i).integrable_comp_of_integrable hg).prod_right_ae] with y hy
  obtain ⟨P,hP⟩ := hp i y
  change Integrable (fun z => g (update y i z)) plane at hy
  simp_rw [hP] at hy
  by_cases hyE : y ∈ E
  · have ht (z : ℂ) : (E ∩ tube i c r).indicator g (update y i z) =
        (Metric.closedBall (c y) r).indicator (fun v => ‖P.eval v‖^2) z := by
      simp [indicator,tube,hc',he',hyE,hP]
    simp_rw [ht,indicator_of_mem ((he' y _).mpr hyE),hP]
    rw [integral_indicator measurableSet_closedBall]
    exact planar P (c y) hr hy
  simp [indicator,he',hyE]

#print axioms slice

end ADM.Quantum.AntiWick.Infinite.Shell

import SliceMollifyBase

/-! # Exact commutation with the strong generator on its domain -/
noncomputable section
namespace ADM.Slice.GroupLaw
open Filter Set MeasureTheory Pair
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E}

theorem mollify_deriv (hu : GroupLaw U) (x : ↥(domain U)) (σ : ℝ) :
    HasDerivAt (fun t => U t (mollify U x.val σ)) (mollify U (velocity U x) σ) 0 := by
  simp_rw [hu.mollify_commute x.val σ]
  exact ((hu.mollifyCLM σ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (domain_deriv x)

/-- The same Gaussian multiplier on the full strong generator domain. -/
def smooth (hu : GroupLaw U) (x : ↥(domain U)) (σ : ℝ) : ↥(domain U) :=
  ⟨mollify U x.val σ,_,hu.mollify_deriv x σ⟩

@[simp] theorem smooth_val (hu : GroupLaw U) (x : ↥(domain U)) (σ : ℝ) :
    (hu.smooth x σ).val = mollify U x.val σ := rfl

theorem energy_smooth (hu : GroupLaw U) (x : ↥(domain U)) (σ : ℝ) :
    energy U (hu.smooth x σ) = mollify U (energy U x) σ := by
  have hv : velocity U (hu.smooth x σ) = mollify U (velocity U x) σ :=
    (domain_deriv (hu.smooth x σ)).unique (hu.mollify_deriv x σ)
  rw [energy_eq,hv,energy_eq]
  exact (map_smul (hu.mollifyCLM σ) Complex.I (velocity U x)).symm

theorem smooth_tendsto (hu : GroupLaw U) (x : ↥(domain U)) :
    Tendsto (fun σ => (hu.smooth x σ).val) (𝓝[>] 0)
      (𝓝 ((Real.sqrt Real.pi:ℂ) • x.val)) :=
  hu.mollify_tendsto x.val

theorem energy_smooth_tendsto (hu : GroupLaw U) (x : ↥(domain U)) :
    Tendsto (fun σ => energy U (hu.smooth x σ)) (𝓝[>] 0)
      (𝓝 ((Real.sqrt Real.pi:ℂ) • energy U x)) := by
  simp_rw [hu.energy_smooth]
  exact hu.mollify_tendsto (energy U x)

/-- The zero smoothed vector stays zero. For unit inputs this case is excluded
for all sufficiently small positive widths. -/
def normalizedSmooth (hu : GroupLaw U) (x : ↥(domain U)) (σ : ℝ) : ↥(domain U) :=
  (‖mollify U x.val σ‖:ℂ)⁻¹ • hu.smooth x σ

@[simp] theorem normalizedSmooth_val (hu : GroupLaw U) (x : ↥(domain U)) (σ : ℝ) :
    (hu.normalizedSmooth x σ).val =
      (‖mollify U x.val σ‖:ℂ)⁻¹ • mollify U x.val σ := rfl

theorem energy_normalizedSmooth (hu : GroupLaw U) (x : ↥(domain U)) (σ : ℝ) :
    energy U (hu.normalizedSmooth x σ) =
      (‖mollify U x.val σ‖:ℂ)⁻¹ • mollify U (energy U x) σ := by
  rw [normalizedSmooth,map_smul,hu.energy_smooth]

#print axioms mollify_deriv
#print axioms energy_smooth
#print axioms energy_smooth_tendsto
#print axioms energy_normalizedSmooth
end ADM.Slice.GroupLaw

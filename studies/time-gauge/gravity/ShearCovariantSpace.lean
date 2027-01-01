import ShearCovariantOrbit
import ShearSingular

/-! # Covariance on the smooth ADM configuration space
The family of state maps need not be a representation for the conclusion.
For one preparation even pointwise covariance of its predictions suffices.
-/
noncomputable section
namespace ADM.Quantum.Shear
open MeasureTheory Set Filter TopologicalSpace
open scoped InnerProductSpace Topology
attribute [local instance] VolumeLaw.cylinders
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 235000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem POVM.single_orbit (M : POVM H) {x : H} (hx : ‖x‖ = 1)
    (v : Profile → ℝ → H) (hv : ∀ P s, ‖v P s‖ = 1)
    (cov : ∀ P s, M.law (v P s) = (M.law x).map (pull P s)) :
    ∃ P : Profile, DiscreteOrbit (v P) := by
  haveI := M.probability x hx
  obtain ⟨P,hP⟩ := orbit_singular (M.law x)
  refine ⟨P,discrete_of_orthonormal ⟨hv P,?_⟩⟩
  intro s t hst
  apply M.orthogonal (hv P s) (hv P t)
  rw [cov,cov]
  exact hP s t hst

abbrev Implementation (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  Profile → ℝ → H ≃ₗᵢ[ℂ] H

def Covariant (M : POVM H) (U : Implementation H) : Prop :=
  ∀ (P : Profile) (s : ℝ) (x : H), ‖x‖ = 1 →
    M.law (U P s x) = (M.law x).map (pull P s)

variable {M : POVM H} {U : Implementation H}

/-- For each unit vector there is one profile separating its entire real orbit. -/
theorem Covariant.orbit (h : Covariant M U) {x : H} (hx : ‖x‖ = 1) :
    ∃ P : Profile, DiscreteOrbit (fun s => U P s x) :=
  M.single_orbit hx (fun P s => U P s x)
    (fun P s => ((U P s).norm_map x).trans hx) (fun P s => h P s x hx)

/-- Even a discontinuous choice of phase leaves the obstruction unchanged. -/
theorem Covariant.phase_independent (h : Covariant M U) {x : H} (hx : ‖x‖ = 1) :
    ∃ P : Profile, ∀ a : ℝ → ℂ, (∀ t, ‖a t‖ = 1) →
      DiscreteOrbit (fun t => a t • U P t x) := by
  obtain ⟨P,hP⟩ := h.orbit hx
  exact ⟨P,hP.rephase⟩

private theorem unit_scaled {x : H} (hx : x ≠ 0) : ‖(‖x‖:ℂ)⁻¹ • x‖ = 1 := by
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem Covariant.nonseparable (h : Covariant M U) [Nontrivial H] : ¬ SeparableSpace H := by
  obtain ⟨x,hx⟩ := exists_ne (0 : H)
  obtain ⟨_,ho⟩ := h.orbit (unit_scaled hx)
  exact ho.nonseparable

theorem Covariant.no_regular (h : Covariant M U) [Nontrivial H] :
    ¬ ∀ P : Profile, ∀ x : H,
      ContinuousAt (fun t => toWeakSpace ℂ H (U P t x)) 0 := by
  obtain ⟨x,hx⟩ := exists_ne (0 : H)
  obtain ⟨P,ho⟩ := h.orbit (unit_scaled hx)
  exact fun k => ho.weak 0 (k P _)

/-- A common shear works for every pair from a countable family of
arbitrary vectors. The auxiliary sum of normalized laws is s-finite. -/
theorem Covariant.countable_family (h : Covariant M U) {ι : Type*} [Countable ι] (v : ι → H) :
    ∃ P : Profile, ∀ s t : ℝ, s ≠ t → ∀ i j, ⟪U P s (v i),U P t (v j)⟫_ℂ = 0 := by
  classical
  let w := fun i => (‖v i‖:ℂ)⁻¹ • v i
  let μ := fun i => if v i = 0 then (0 : Measure Q) else M.law (w i)
  haveI : ∀ i, IsFiniteMeasure (μ i) := by
    intro i
    by_cases hi : v i = 0
    · simp only [μ,hi,if_true]
      infer_instance
    · haveI := M.probability _ (unit_scaled hi)
      simp only [μ,if_neg hi,w]
      infer_instance
  obtain ⟨P,hP⟩ := orbit_singular_sfinite (Measure.sum μ)
  refine ⟨P,?_⟩
  intro s t hst i j
  by_cases hi : v i = 0
  · simp [hi]
  by_cases hj : v j = 0
  · simp [hj]
  have hs := (hP s t hst).mono (Measure.map_mono (Measure.le_sum μ i) (measurable_pull P s))
    (Measure.map_mono (Measure.le_sum μ j) (measurable_pull P t))
  have ei : μ i = M.law (w i) := if_neg hi
  have ej : μ j = M.law (w j) := if_neg hj
  rw [ei,ej,← h P s _ (unit_scaled hi),← h P t _ (unit_scaled hj)] at hs
  have he := M.orthogonal (((U P s).norm_map (w i)).trans (unit_scaled hi))
    (((U P t).norm_map (w j)).trans (unit_scaled hj)) hs
  have ai := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hi))
  have aj := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hj))
  simp only [w,map_smul,inner_smul_left,inner_smul_right] at he
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left aj)).resolve_left (by simpa using ai)

#print axioms POVM.single_orbit
#print axioms Covariant.orbit
#print axioms Covariant.phase_independent
#print axioms Covariant.nonseparable
#print axioms Covariant.no_regular
#print axioms Covariant.countable_family
end ADM.Quantum.Shear

import ShearCovariantSpace

/-! # A single shear separates every preparation in any separable sector
The profile may depend on the sector. Different translates are orthogonal
as whole sectors. The ambient space need not be separable.
-/
noncomputable section
namespace ADM.Quantum.Shear
open MeasureTheory Set Filter TopologicalSpace
open scoped InnerProductSpace Topology
attribute [local instance] VolumeLaw.cylinders
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 235000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {M : POVM H} {U : Implementation H}

theorem Covariant.separable_set (h : Covariant M U) {S : Set H} (hS : IsSeparable S) :
    ∃ P : Profile, ∀ s t : ℝ, s ≠ t → ∀ x ∈ S, ∀ y ∈ S, ⟪U P s x,U P t y⟫_ℂ = 0 := by
  obtain ⟨d,_,hd,hcl⟩ := hS.exists_countable_dense_subset
  haveI : Countable d := Set.countable_coe_iff.mpr hd
  obtain ⟨P,hP⟩ := h.countable_family (Subtype.val : d → H)
  refine ⟨P,?_⟩
  intro s t hst x hx y hy
  have hright : IsClosed {b : H | ⟪U P s x,U P t b⟫_ℂ = 0} :=
    isClosed_eq (continuous_const.inner (U P t).continuous) continuous_const
  refine closure_minimal ?_ hright (hcl hy)
  intro b hb
  have hleft : IsClosed {a : H | ⟪U P s a,U P t b⟫_ℂ = 0} :=
    isClosed_eq ((U P s).continuous.inner continuous_const) continuous_const
  exact closure_minimal (fun a ha => hP s t hst ⟨a,ha⟩ ⟨b,hb⟩) hleft (hcl hx)

theorem Covariant.separable_sector (h : Covariant M U) (K : Submodule ℂ H) [SeparableSpace K] :
    ∃ P : Profile, ∀ s t : ℝ, s ≠ t → ∀ x y : K, ⟪U P s x,U P t y⟫_ℂ = 0 := by
  obtain ⟨P,hP⟩ := h.separable_set (IsSeparable.of_subtype (K : Set H))
  exact ⟨P,fun s t hst x y => hP s t hst x x.property y y.property⟩

/-- No nonzero separable subspace can carry even an invariant restriction
of these state maps. The POVM need not take values in that subspace. -/
theorem Covariant.no_invariant_sector (h : Covariant M U) (K : Submodule ℂ H)
    [SeparableSpace K] [Nontrivial K] :
    ¬ ∀ (P : Profile) (s : ℝ) (x : K), U P s x ∈ K := by
  intro hinv
  have hr : IsSeparable (K : Set H) := IsSeparable.of_subtype _
  obtain ⟨x,hx⟩ := exists_ne (0:K)
  obtain ⟨P,ho⟩ := h.orbit (x:=((‖(x:H)‖:ℂ)⁻¹) • (x:H)) (by
    have hne : (x:H) ≠ 0 := fun e => hx (Subtype.ext e)
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)])
  have e := separable_preimage ho.orthonormal hr
  have full : (univ : Set ℝ).Countable := by
    apply e.mono
    intro s _
    exact hinv P s ⟨_,K.smul_mem _ x.property⟩
  exact (NeZero.ne (volume : Measure ℝ)) (Measure.measure_univ_eq_zero.mp (full.measure_zero volume))

theorem DiscreteOrbit.not_integrable {v : ℝ → H} (h : DiscreteOrbit v)
    (μ : Measure ℝ) [NoAtoms μ] [NeZero μ] : ¬ Integrable v μ :=
  fun hi => h.nonmeasurable μ hi.aestronglyMeasurable

#print axioms Covariant.orbit
#print axioms Covariant.separable_set
#print axioms Covariant.separable_sector
#print axioms Covariant.no_invariant_sector
#print axioms DiscreteOrbit.not_integrable
end ADM.Quantum.Shear

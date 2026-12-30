import JetStatesKernels

/-! # Atomic part at zero variance and domination of the physical amplitude -/
noncomputable section
namespace ADM.Quantum.JetStates
open TorusSpace hiding field
open JetWard HalfFock HalfFock.Moments HalfFock.Variance MeasureTheory
open Half.Classification (fibre norm_integrable moment_zero)
open scoped InnerProductSpace NNReal
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1230000

variable {u : Interaction} {Λ : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {J : Cyclic u Λ →ₗ[ℂ] E} {μ : Measure ℝ≥0}

theorem origin_symbol (u : Interaction) (Λ : ℝ) (p : Cyclic u Λ) :
    origin (symbol u Λ p) = amplitude u Λ p := by
  have h := factor_amplitude u Λ (origin.comp (symbol u Λ))
    (fun f q => by rw [LinearMap.comp_apply,symbol_normal,origin_normal]) p
  rw [LinearMap.comp_apply,LinearMap.comp_apply,symbol_unit,origin_one,smul_eq_mul,mul_one] at h
  exact h

def Dominates (J : Cyclic u Λ →ₗ[ℂ] E) (r : ℝ) : Prop :=
  ∀ p, r * ‖amplitude u Λ p‖^2 ≤ ‖J p‖^2

theorem Represents.norm_sq (h : Represents J μ) (hm : HasMoments μ) (p : Cyclic u Λ) :
    ‖J p‖^2 = ∫ t, ‖fibre (symbol u Λ p) t‖^2 ∂μ := by
  have e := (represents_iff hm).mp h p p
  rw [inner_self_eq_norm_sq_to_K,mixture_apply] at e
  simp only [moment_sq,integral_complex_ofReal] at e
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact e

theorem fibre_zero_sq (p : P) : ‖fibre p 0‖^2 = ‖origin p‖^2 := by
  have e := moment_sq (Real.sqrt ((0:ℝ≥0):ℝ)) p
  rw [NNReal.coe_zero,Real.sqrt_zero,moment_zero,origin_square] at e
  rw [fibre,NNReal.coe_zero,Real.sqrt_zero]
  exact Complex.ofReal_injective e.symm

theorem Represents.dominates (h : Represents J μ) (hm : HasMoments μ) :
    Dominates J (μ.real {0}) := by
  intro p
  rw [h.norm_sq hm,← origin_symbol,← fibre_zero_sq,← smul_eq_mul,← integral_singleton (fun t => ‖fibre (symbol u Λ p) t‖^2) (0 : ℝ≥0)]
  exact setIntegral_le_integral (norm_integrable hm _) (Filter.Eventually.of_forall
    fun _ => sq_nonneg _)

def addAtom (μ : Measure ℝ≥0) (r : ℝ) :=
  μ + ENNReal.ofReal r • Measure.dirac (0:ℝ≥0)

theorem addAtom_moments (hm : HasMoments μ) (r : ℝ) : HasMoments (addAtom μ r) := by
  intro n
  exact (hm n).add_measure
    ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)

theorem addAtom_mass (hm : HasMoments μ) (r : ℝ) : r ≤ (addAtom μ r).real {0} := by
  letI := (addAtom_moments hm r).finite
  rw [measureReal_def,← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _),
    addAtom,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_singleton _),
    smul_eq_mul,mul_one]
  exact le_add_self

theorem addAtom_mixture (hm : HasMoments μ) {r : ℝ} (hr : 0 ≤ r) :
    mixture (addAtom_moments hm r) = mixture hm + (r:ℂ) • origin := by
  apply LinearMap.ext
  intro p
  have hi : Integrable (fun t : ℝ≥0 => moment (Real.sqrt (t:ℝ)) p) μ :=
    (hm.polynomial (poly p)).congr (Filter.Eventually.of_forall fun t => poly_sqrt p t.property)
  rw [mixture_apply,LinearMap.add_apply,mixture_apply,LinearMap.smul_apply,addAtom,
    integral_add_measure hi ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal hr,NNReal.coe_zero,Real.sqrt_zero,
    moment_zero,Complex.real_smul,smul_eq_mul]

namespace Kinematic
variable (h : Kinematic J)
include h

theorem full_pair (p q : Cyclic u Λ) :
    ⟪J p,J q⟫_ℂ = h.moments (adj (symbol u Λ p) * symbol u Λ q) := by
  rw [h.through p,h.through q,h.pairing]

theorem residual_positive {r : ℝ} (hd : Dominates J r) :
    Positive (h.moments - (r:ℂ) • origin) := by
  intro p
  obtain ⟨q,rfl⟩ := symbol_onto u Λ p
  rw [LinearMap.sub_apply,LinearMap.smul_apply,origin_square,origin_symbol,smul_eq_mul,
    ← h.full_pair,inner_self_eq_norm_sq_to_K]
  change Nonnegative ((‖J q‖:ℂ)^2 - (r:ℂ) * _)
  rw [← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_sub]
  exact ⟨rfl,sub_nonneg.mpr (hd q)⟩

/-- The atom criterion is existential. A determinate variance law is not required. -/
theorem dominates_iff {r : ℝ} (hr : 0 ≤ r) :
    Dominates J r ↔ ∃ μ : Measure ℝ≥0, HasMoments μ ∧ IsProbabilityMeasure μ ∧
      Represents J μ ∧ r ≤ μ.real {0} := by
  constructor
  · intro hd
    have hi : Invariant (h.moments - (r:ℂ) • origin) := by
      intro X p
      rw [LinearMap.sub_apply,LinearMap.smul_apply,origin_D,h.invariant X p,smul_zero,sub_zero]
    obtain ⟨ν,hn,he⟩ := (HalfFock.Moments.representation _).mp ⟨hi,h.residual_positive hd⟩
    have hmix : mixture (addAtom_moments hn r) = h.moments := by
      rw [addAtom_mixture hn hr,he,sub_add_cancel]
    refine ⟨addAtom ν r,addAtom_moments hn r,?_,?_,addAtom_mass hn r⟩
    · exact (mixture_normalized _).mp (by rw [hmix,h.normalized])
    · apply (represents_iff (addAtom_moments hn r)).mpr
      intro p q
      rw [hmix,h.full_pair]
  · rintro ⟨μ,hm,_,he,hb⟩ p
    exact (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans (he.dominates hm p)

end Kinematic

#print axioms origin_symbol
#print axioms Represents.dominates
#print axioms Kinematic.dominates_iff
end ADM.Quantum.JetStates

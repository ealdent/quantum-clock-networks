import HalfUniversal
import HalfMomentsRigidity


/-!
# All symmetric normalized pairings on the one-channel ADM tests

Spatial symmetry first forces descent. Normal symmetry then turns the
whole reduced form into the moments of a single invariant functional.
The measure parameter is the variance, including zero.
-/
noncomputable section
namespace ADM.Quantum.Half.Classification
open TorusSpace Weight HalfFock HalfFock.Variance MeasureTheory
open scoped ComplexConjugate InnerProductSpace NNReal
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 1400000

variable {u : Interaction} {Λ : ℝ} (s : Reference (effective u Λ))
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (J : Tests u Λ →ₗ[ℂ] E)

def state : Dual.State u Λ := (innerSL ℂ (J (start _))).toLinearMap.comp J

def residual : P →ₗ[ℂ] ℂ := (state J).comp (sectionMap (effective u Λ))

theorem state_apply (p : Tests u Λ) : state J p = ⟪J (start _),J p⟫_ℂ := rfl

theorem residual_apply (p : P) : residual J p = ⟪J (start _),viaSection J p⟫_ℂ := rfl

theorem section_unit : viaSection J 1 = J (start _) := by
  rw [viaSection,LinearMap.comp_apply,section_one]

theorem residual_one (hu : ‖J (start _)‖ = 1) : residual J 1 = 1 := by
  rw [residual_apply,section_unit,inner_self_eq_norm_sq_to_K,hu]
  simp

/-- A fibre pairing on the Fock space of the reduced real half-density. -/
def gaussian (t : ℝ≥0) (p q : P) : ℂ :=
  ⟪embed (rescale (Real.sqrt (t:ℝ)) p),embed (rescale (Real.sqrt (t:ℝ)) q)⟫_ℂ

theorem gaussian_moment (t : ℝ≥0) (p q : P) :
    gaussian t p q = moment (Real.sqrt (t:ℝ)) (adj p*q) := by
  rw [gaussian,embed_inner,form_apply,moment_apply,map_mul (rescale _),rescale_adj]

/-- Equality of all matrix elements on the original metric tests. -/
def Represents (μ : Measure ℝ≥0) : Prop := ∀ p q : Tests u Λ,
  ⟪J p,J q⟫_ℂ = ∫ t : ℝ≥0, gaussian t (reduce s p) (reduce s q) ∂μ

theorem represents_iff {μ : Measure ℝ≥0} (h : Moments.HasMoments μ) :
    Represents s J μ ↔ ∀ p q : Tests u Λ,
      ⟪J p,J q⟫_ℂ = Moments.mixture h (adj (reduce s p) * reduce s q) := by
  simp only [Represents,gaussian_moment,Moments.mixture_apply]

variable (hd : SpatialSym s J) (hn : NormalSym s J)

section Descent
include hd

theorem state_reduce (p : Tests u Λ) : state J p = residual J (reduce s p) := by
  rw [state_apply,residual_apply,← via_reduction s J hd]

theorem residual_invariant : Moments.Invariant (residual J) := by
  intro X p
  have he := hd X (start _) (sectionMap _ p)
  rw [each_shift s J hd,reduce_unit,D_one,map_zero,inner_zero_left,
    each_shift s J hd,reduce_section] at he
  exact he.symm

include hn

theorem field_symmetric (N : R) (p q : P) :
    ⟪viaSection J (HalfFock.field N*p),viaSection J q⟫_ℂ =
      ⟪viaSection J p,viaSection J (HalfFock.field N*q)⟫_ℂ := by
  have he := hn N (sectionMap _ p) (sectionMap _ q)
  rw [each_normal s J hd,each_normal s J hd,reduce_section,reduce_section] at he
  exact he

theorem by_section (p q : P) :
    ⟪viaSection J p,viaSection J q⟫_ℂ = residual J (adj p*q) := by
  induction p using polys_induction generalizing q with
  | constant c =>
    have h : lit c = c • (1:P) := by rw [← lit_mul,mul_one]
    rw [adj_lit,lit_mul,map_smul,smul_eq_mul,h,map_smul,section_unit,
      inner_smul_left,residual_apply]
  | add p r hp hr =>
    rw [map_add,inner_add_left,hp,hr,map_add,add_mul,map_add]
  | step f p ih =>
    rw [field_symmetric s J hd hn,ih,adj_mul,adj_field,mul_comm (HalfFock.field f) (adj p),mul_assoc]

theorem gram (p q : Tests u Λ) :
    ⟪J p,J q⟫_ℂ = residual J (adj (reduce s p) * reduce s q) := by
  rw [via_reduction s J hd,via_reduction s J hd,by_section s J hd hn]

theorem state_gram (p q : Tests u Λ) :
    state J (OrderTest.times (OrderTest.adj p) q) = ⟪J p,J q⟫_ℂ := by
  rw [state_reduce s J hd,gram s J hd hn,OrderTest.times,OrderTest.adj,
    reduce_mul,reduce_conj]

theorem state_squares : SquarePositive (state J) := by
  intro p
  refine ⟨‖J p‖^2,sq_nonneg _,?_⟩
  rw [OrderTest.square,state_gram s J hd hn,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

theorem residual_positive : Moments.Positive (residual J) := by
  intro p
  rw [← by_section s J hd hn,inner_self_eq_norm_sq_to_K]
  change Moments.Nonnegative ((↑‖viaSection J p‖ : ℂ)^2)
  rw [← Complex.ofReal_pow]
  exact ⟨rfl,sq_nonneg _⟩

theorem residual_ordered (p : P) (h : ∀ f, 0 ≤ (p.val f).re) : 0 ≤ (residual J p).re :=
  (residual_invariant s J hd).ordered (residual_positive s J hd hn) p h

theorem distribution (hu : ‖J (start _)‖ = 1) :
    ∃ (μ : Measure ℝ≥0) (h : Moments.HasMoments μ), IsProbabilityMeasure μ ∧
      Moments.mixture h = residual J :=
  (Moments.states _).mp ⟨residual_invariant s J hd,residual_positive s J hd hn,
    residual_one J hu⟩

theorem classify (hu : ‖J (start _)‖ = 1) :
    ∃ μ : Measure ℝ≥0, Moments.HasMoments μ ∧ IsProbabilityMeasure μ ∧ Represents s J μ := by
  obtain ⟨μ,h,hμ,he⟩ := distribution s J hd hn hu
  exact ⟨μ,h,hμ,(represents_iff s J h).mpr fun p q => by rw [he,gram s J hd hn]⟩

end Descent

theorem Represents.residual_eq {μ : Measure ℝ≥0} (hr : Represents s J μ)
    (h : Moments.HasMoments μ) : Moments.mixture h = residual J := by
  apply LinearMap.ext
  intro p
  have he := (represents_iff s J h).mp hr (start _) (sectionMap _ p)
  rw [reduce_unit,reduce_section,show adj 1 = 1 by rw [← lit_one,adj_lit,map_one],one_mul] at he
  exact he.symm

theorem Represents.normal {μ : Measure ℝ≥0} (hr : Represents s J μ) : NormalSym s J := by
  intro N p q
  rw [hr,hr,normal_image,normal_image]
  simp only [gaussian_moment,adj_mul,adj_field]
  rw [mul_comm (HalfFock.field N) (adj (reduce s p)),mul_assoc]

theorem Represents.spatial {μ : Measure ℝ≥0} (hr : Represents s J μ) : SpatialSym s J := by
  intro X p q
  rw [hr,hr,spatial_image,spatial_image]
  simp only [gaussian,rescale_D,symmetric_D]

theorem Represents.unit {μ : Measure ℝ≥0} [IsProbabilityMeasure μ]
    (hr : Represents s J μ) : ‖J (start _)‖ = 1 := by
  have he := hr (start _) (start _)
  simp only [reduce_unit,gaussian,map_one,inner_self_eq_norm_sq_to_K,embed_one,
    integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at he
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  exact Complex.ofReal_injective (by rw [Complex.ofReal_pow,Complex.ofReal_pow]; exact he)

theorem classification :
    SpatialSym s J ∧ NormalSym s J ∧ ‖J (start _)‖ = 1 ↔
      ∃ μ : Measure ℝ≥0, Moments.HasMoments μ ∧ IsProbabilityMeasure μ ∧ Represents s J μ := by
  refine ⟨fun h => classify s J h.1 h.2.1 h.2.2,?_⟩
  rintro ⟨μ,_,hμ,hr⟩
  letI := hμ
  exact ⟨hr.spatial s J,hr.normal s J,hr.unit s J⟩

#print axioms state_gram
#print axioms state_squares
#print axioms residual_ordered
#print axioms classification
end ADM.Quantum.Half.Classification

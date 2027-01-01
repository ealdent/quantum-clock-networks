import JetStatesMoments
import JetStatesSymbol
import HalfClassificationRealize

/-!
# Exact classification on the cyclic domain

No nonzero effective scalar potential is assumed. The variance measure
need not be unique, but its entire sequence of moments is determined.
-/
noncomputable section
namespace ADM.Quantum.JetStates
open TorusSpace hiding field
open JetWard HalfFock HalfFock.Moments HalfFock.Variance MeasureTheory
open Half.Classification (gaussian gaussian_moment)
open scoped InnerProductSpace NNReal
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1210000

theorem symbol_word (u : Interaction) (Λ : ℝ) (xs : List R) :
    symbol u Λ (cyclicWord u Λ xs) = mon xs := by
  induction xs with
  | nil => exact symbol_unit u Λ
  | cons f fs ih => rw [cyclicWord_cons,symbol_normal,ih,mon]

variable {u : Interaction} {Λ : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {J : Cyclic u Λ →ₗ[ℂ] E} {μ ν : Measure ℝ≥0}

theorem Kinematic.through (h : Kinematic J) (p : Cyclic u Λ) :
    J p = h.model.apply (symbol u Λ p) := by
  induction p using cyclic_induction u Λ with
  | h0 => rw [map_zero,map_zero,map_zero]
  | hadd p q ih ik => rw [map_add,map_add,map_add,ih,ik]
  | hsmul c p ih => rw [map_smul,map_smul,map_smul,ih]
  | hword xs => rw [symbol_word,h.model_word]

def Represents (J : Cyclic u Λ →ₗ[ℂ] E) (μ : Measure ℝ≥0) : Prop :=
  ∀ p q, ⟪J p,J q⟫_ℂ = ∫ t, gaussian t (symbol u Λ p) (symbol u Λ q) ∂μ

theorem represents_iff (hm : HasMoments μ) :
    Represents J μ ↔ ∀ p q, ⟪J p,J q⟫_ℂ =
      mixture hm (adj (symbol u Λ p) * symbol u Λ q) := by
  simp only [Represents,gaussian_moment,mixture_apply]

theorem Kinematic.classify (h : Kinematic J) :
    ∃ μ : Measure ℝ≥0, HasMoments μ ∧ IsProbabilityMeasure μ ∧ Represents J μ := by
  obtain ⟨μ,hm,hu,hg⟩ := h.represent
  refine ⟨μ,hm,hu,(represents_iff hm).mpr (fun p q => ?_)⟩
  rw [h.through p,h.through q,hg]

theorem Represents.kinematic (hr : Represents J μ) (hm : HasMoments μ)
    (hu : IsProbabilityMeasure μ) : Kinematic J where
  unit := by
    rw [(represents_iff hm).mp hr,symbol_unit,show adj 1 = 1 by rw [← lit_one,adj_lit,map_one],
      one_mul]
    exact (mixture_normalized hm).mpr hu
  normal f p q := by
    rw [hr,hr,symbol_normal,symbol_normal]
    simp only [gaussian_moment,adj_mul,adj_field]
    rw [mul_comm (field f) (adj (symbol u Λ p)),mul_assoc]
  spatial X p q := by
    rw [hr,hr,symbol_spatial,symbol_spatial]
    simp only [gaussian,rescale_D,symmetric_D]

theorem classification (J : Cyclic u Λ →ₗ[ℂ] E) :
    Kinematic J ↔ ∃ μ : Measure ℝ≥0, HasMoments μ ∧ IsProbabilityMeasure μ ∧ Represents J μ := by
  refine ⟨fun h => h.classify,?_⟩
  rintro ⟨μ,hm,hu,hr⟩
  exact hr.kinematic hm hu

theorem Represents.same_moments (hr : Represents J μ) (hm : HasMoments μ) (hn : HasMoments ν) :
    Represents J ν ↔ ∀ n : ℕ, (∫ t : ℝ≥0, (t:ℝ)^n ∂μ) = ∫ t : ℝ≥0, (t:ℝ)^n ∂ν := by
  rw [← mixture_eq_iff hm hn,represents_iff hn]
  have h := (represents_iff hm).mp hr
  constructor
  · intro k
    apply LinearMap.ext
    intro p
    obtain ⟨q,rfl⟩ := symbol_onto u Λ p
    have e := (h (cyclicUnit u Λ) q).symm.trans (k (cyclicUnit u Λ) q)
    rwa [symbol_unit,show adj 1 = 1 by rw [← lit_one,adj_lit,map_one],one_mul] at e
  · intro he p q
    rw [← he,h]

open Half.Classification (sector includeSector includeSector_dense superpose_inner)

def realize (u : Interaction) (Λ : ℝ) (hm : HasMoments μ) :
    Cyclic u Λ →ₗ[ℂ] sector hm := (includeSector hm).comp (symbol u Λ)

theorem realize_dense (u : Interaction) (Λ : ℝ) (hm : HasMoments μ) :
    DenseRange (realize u Λ hm) := by
  intro x
  refine closure_mono ?_ (includeSector_dense hm x)
  rintro _ ⟨p,rfl⟩
  obtain ⟨q,rfl⟩ := symbol_onto u Λ p
  exact ⟨q,rfl⟩

theorem realize_represents (u : Interaction) (Λ : ℝ) (hm : HasMoments μ) :
    Represents (realize u Λ hm) μ :=
  fun p q => superpose_inner hm (symbol u Λ p) (symbol u Λ q)

theorem realize_kinematic (u : Interaction) (Λ : ℝ) (hm : HasMoments μ)
    [IsProbabilityMeasure μ] : Kinematic (realize u Λ hm) :=
  (realize_represents u Λ hm).kinematic hm inferInstance

#print axioms symbol_word
#print axioms Kinematic.through
#print axioms classification
#print axioms Represents.same_moments
#print axioms realize_dense
#print axioms realize_represents
#print axioms realize_kinematic
end ADM.Quantum.JetStates

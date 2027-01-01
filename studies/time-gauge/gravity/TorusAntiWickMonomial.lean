import TorusAntiWickGaussian

/-! # Occupation monomials with finite support in an arbitrary family of modes -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open Bargmann (coherentCoeff mono weight weight_pos)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 900000

open ProbabilityTheory

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

def factorials (μ : Multiset κ) : ℝ := ∏ i ∈ μ.toFinset, ((μ.count i).factorial : ℝ)

def coeff (μ : Multiset κ) (z : κ → ℂ) : ℂ :=
  mono μ z / (Real.sqrt (factorials μ) : ℂ)

theorem coeff_measurable (μ : Multiset κ) : Measurable (coeff μ) := by
  have h : Measurable (mono μ) := by
    induction μ using Multiset.induction_on with
    | empty => exact measurable_const
    | cons i μ ih =>
      rw [show mono (i ::ₘ μ) = fun z => z i * mono μ z from funext (Bargmann.mono_cons i μ)]
      exact (measurable_pi_apply i).mul ih
  exact h.div_const _

theorem factorials_embed (e : ι ↪ κ) (μ : Multiset ι) :
    factorials (μ.map e) = factorials μ := by
  unfold factorials
  rw [Multiset.toFinset_map,Finset.prod_image e.injective.injOn]
  simp only [Multiset.count_map_eq_count' _ _ e.injective]

theorem coeff_embed (e : ι ↪ κ) (μ : Multiset ι) (z : κ → ℂ) :
    coeff (μ.map e) z = coeff μ (z ∘ e) := by
  rw [coeff,coeff,factorials_embed,mono,mono,Multiset.map_map]

theorem factorials_add {μ ν : Multiset κ} (h : Disjoint μ.toFinset ν.toFinset) :
    factorials (μ+ν) = factorials μ * factorials ν := by
  unfold factorials
  rw [Multiset.toFinset_add,Finset.prod_union h]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    have hn : i ∉ ν := fun he => Finset.disjoint_left.mp h hi (Multiset.mem_toFinset.mpr he)
    rw [Multiset.count_add,Multiset.count_eq_zero_of_notMem hn,Nat.add_zero]
  · apply Finset.prod_congr rfl
    intro i hi
    have hn : i ∉ μ := fun he => Finset.disjoint_left.mp h (Multiset.mem_toFinset.mpr he) hi
    rw [Multiset.count_add,Multiset.count_eq_zero_of_notMem hn,Nat.zero_add]

theorem coeff_add {μ ν : Multiset κ} (h : Disjoint μ.toFinset ν.toFinset) (z : κ → ℂ) :
    coeff (μ+ν) z = coeff μ z * coeff ν z := by
  have hμ : 0 ≤ factorials μ := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
  rw [coeff,coeff,coeff,factorials_add h,Real.sqrt_mul hμ,Complex.ofReal_mul,
    div_mul_div_comm,mono,mono,mono,Multiset.map_add,Multiset.prod_add]

theorem coeff_finite [Fintype ι] (μ : Multiset ι) (z : ι → ℂ) :
    coeff μ z = coherentCoeff μ z := by
  have h : factorials μ = ∏ i, ((μ.count i).factorial : ℝ) := by
    refine Finset.prod_subset (Finset.subset_univ _) ?_
    intro i _ hi
    simp only [Multiset.mem_toFinset] at hi
    simp [Multiset.count_eq_zero_of_notMem hi]
  rw [coeff,coherentCoeff,weight,h]

omit [DecidableEq ι] [DecidableEq κ] in
theorem supported (μ : Multiset κ) (e : ι ↪ κ) (h : ∀ i ∈ μ, i ∈ Set.range e) :
    ∃ μ' : Multiset ι, μ'.map e = μ := by
  induction μ using Multiset.induction_on with
  | empty => exact ⟨0,rfl⟩
  | cons i μ ih =>
    obtain ⟨j,hj⟩ := h i (Multiset.mem_cons_self i μ)
    obtain ⟨m,hm⟩ := ih fun k hk => h k (Multiset.mem_cons_of_mem hk)
    exact ⟨j ::ₘ m,by rw [Multiset.map_cons,hj,hm]⟩

def matrix (f : (κ → ℂ) → ℝ) (μ ν : Multiset κ) :=
  ∫ z, coeff μ z * (f z : ℂ) * conj (coeff ν z) ∂law κ

theorem matrix_finite [Fintype ι] (f : (ι → ℂ) → ℝ) (μ ν : Multiset ι) :
    matrix f μ ν = AntiWick.matrix f μ ν := by
  have he (z : ι → ℂ) : joint z = (π ^ Fintype.card ι)⁻¹ * envelope z * envelope z := by
    rw [joint]
    simp only [density,Finset.prod_div_distrib,← Real.exp_sum,Finset.sum_neg_distrib,
      Finset.prod_const,Finset.card_univ,envelope,mul_assoc,← Real.exp_add]
    ring_nf
  rw [matrix,AntiWick.matrix,law_integral,area_integral,← integral_smul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [coeff_finite,he,Complex.real_smul,Complex.ofReal_mul,envelope,phi,
    map_mul,Complex.conj_ofReal]
  ring

theorem matrix_marginal (e : ι ↪ κ) (f : (ι → ℂ) → ℝ) (hf : Measurable f)
    (μ ν : Multiset ι) :
    matrix (fun z => f (z ∘ e)) (μ.map e) (ν.map e) = matrix f μ ν := by
  have hm : Measurable (fun z => coeff μ z * (f z : ℂ) * conj (coeff ν z)) :=
    ((coeff_measurable μ).mul (Complex.continuous_ofReal.measurable.comp hf)).mul
      (continuous_star.measurable.comp (coeff_measurable ν))
  rw [matrix,matrix,← (marginal e).map_eq,integral_map (marginal e).measurable.aemeasurable
    hm.aestronglyMeasurable]
  simp only [coeff_embed]

#print axioms coeff_add
#print axioms matrix_finite
#print axioms matrix_marginal

end ADM.Quantum.AntiWick.Infinite

import TorusAntiWickGlobalOperator

/-! # Exact tensor identity on every unobserved mode -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open Bargmann (coherentCoeff mono weight weight_pos)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 900000

open ProbabilityTheory

variable {ι κ : Type}

private theorem independent_product {X Y : (κ → ℂ) → ℂ}
    (hx : Measurable X) (hy : Measurable Y) (hxy : IndepFun X Y (law κ)) :
    (∫ z, X z * Y z ∂law κ) = (∫ z, X z ∂law κ) * ∫ z, Y z ∂law κ := by
  have hp := (indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable).mp hxy
  have h := integral_prod_mul (μ:=(law κ).map X) (ν:=(law κ).map Y)
    (fun x : ℂ => x) (fun y : ℂ => y)
  rw [← hp,integral_map (hx.prodMk hy).aemeasurable
    (measurable_fst.mul measurable_snd).aestronglyMeasurable,
    integral_map (f:=fun z : ℂ => z) hx.aemeasurable aestronglyMeasurable_id,
    integral_map (f:=fun z : ℂ => z) hy.aemeasurable aestronglyMeasurable_id] at h
  exact h

variable [Fintype ι] [DecidableEq κ]

private theorem independent_tail (e : ι ↪ κ) (g : (ι → ℂ) → ℂ) (hg : Measurable g)
    (a b : Multiset κ) (ha : ∀ i, e i ∉ a) (hb : ∀ i, e i ∉ b) :
    IndepFun (fun z => g (z ∘ e)) (fun z => coeff a z * conj (coeff b z)) (law κ) := by
  let S := Finset.univ.image e
  let T := a.toFinset ∪ b.toFinset
  have hd : Disjoint S T := by
    refine Finset.disjoint_left.mpr fun i hi hi' => ?_
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    simp [T,ha,hb] at hi'
  let q : ι → ↥S := fun i => ⟨e i,Finset.mem_image_of_mem e (Finset.mem_univ _)⟩
  let u : ↥T ↪ κ := Function.Embedding.subtype (· ∈ T)
  obtain ⟨a',ha'⟩ := supported a u fun i hi =>
    ⟨⟨i,Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hi)⟩,rfl⟩
  obtain ⟨b',hb'⟩ := supported b u fun i hi =>
    ⟨⟨i,Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hi)⟩,rfl⟩
  have h := coordinates_independent.indepFun_finset S T hd fun _ => measurable_pi_apply _
  have h₁ : Measurable (fun z : ↥S → ℂ => g (z ∘ q)) :=
    hg.comp (measurable_pi_lambda _ fun i => measurable_pi_apply (q i))
  have h₂ : Measurable (fun z : ↥T → ℂ => coeff a' z * conj (coeff b' z)) :=
    (coeff_measurable _).mul (continuous_star.measurable.comp (coeff_measurable _))
  simp only [← ha',← hb',coeff_embed]
  exact h.comp h₁ h₂

omit [Fintype ι] in
private theorem disjoint_map (e : ι ↪ κ) (μ : Multiset ι) (a : Multiset κ)
    (ha : ∀ i, e i ∉ a) : Disjoint (μ.map e).toFinset a.toFinset := by
  refine Finset.disjoint_left.mpr fun i hi hi' => ?_
  obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hi)
  exact ha j (Multiset.mem_toFinset.mp hi')

variable [DecidableEq ι]

/-- All occupations off the selected set are spectators, including arbitrarily
large occupations. Equality of the two tails produces the identity matrix. -/
theorem matrix_tensor (e : ι ↪ κ) (f : (ι → ℂ) → ℝ) (hf : Measurable f)
    (μ ν : Multiset ι) (a b : Multiset κ) (ha : ∀ i, e i ∉ a) (hb : ∀ i, e i ∉ b) :
    matrix (fun z => f (z ∘ e)) (μ.map e + a) (ν.map e + b) =
      if a = b then AntiWick.matrix f μ ν else 0 := by
  let g := fun z => coeff μ z * (f z : ℂ) * conj (coeff ν z)
  have hg : Measurable g :=
    ((coeff_measurable μ).mul (Complex.continuous_ofReal.measurable.comp hf)).mul
      (continuous_star.measurable.comp (coeff_measurable ν))
  have hx : Measurable (fun z : κ → ℂ => g (z ∘ e)) :=
    hg.comp (measurable_pi_lambda _ fun i => measurable_pi_apply (e i))
  have hy : Measurable (fun z => coeff a z * conj (coeff b z)) :=
    (coeff_measurable _).mul (continuous_star.measurable.comp (coeff_measurable _))
  have h := independent_product hx hy (independent_tail e g hg a b ha hb)
  have he : (∫ z, g (z ∘ e) ∂law κ) = AntiWick.matrix f μ ν := by
    rw [← matrix_finite,← matrix_marginal e _ hf,matrix]
    simp only [coeff_embed,g]
  have ht := matrix_one a b
  simp only [matrix,Complex.ofReal_one,mul_one] at ht
  rw [he,ht] at h
  simp only [mul_ite,mul_one,mul_zero] at h
  rw [matrix,← h]
  apply integral_congr_ae
  filter_upwards with z
  rw [coeff_add (disjoint_map e μ a ha),coeff_add (disjoint_map e ν b hb),
    coeff_embed,coeff_embed,map_mul]
  dsimp only [g]
  ring

theorem operator_tensor (e : ι ↪ κ) (f : (ι → ℂ) → ℝ) (hf : Measurable f)
    {C : ℝ} (hC : ∀ z, |f z| ≤ C) (μ ν : Multiset ι) (a b : Multiset κ)
    (ha : ∀ i, e i ∉ a) (hb : ∀ i, e i ∉ b) :
    ⟪basis κ (μ.map e + a),operator (fun z => f (z ∘ e))
      (hf.comp (marginal e).measurable) (fun z => hC (z ∘ e)) (basis κ (ν.map e + b))⟫_ℂ =
      if a = b then ⟪basis ι μ,AntiWick.operator f hf hC (basis ι ν)⟫_ℂ else 0 := by
  rw [operator_matrix,AntiWick.operator_matrix,matrix_tensor _ _ hf _ _ _ _ ha hb]

#print axioms matrix_tensor
#print axioms operator_tensor

end ADM.Quantum.AntiWick.Infinite

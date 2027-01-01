import Separated
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/- The product of the places exists. -/
namespace Room
open MeasureTheory Separated Filter
open scoped InnerProductSpace ComplexConjugate

variable {α : Type} [MeasurableSpace α] (μ : Measure α) [SFinite μ]

omit [SFinite μ] in
/-- A function with a finite square, times another one, on the product. -/
theorem tensor {β : Type} [MeasurableSpace β] (ν : Measure β) [SFinite ν] (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) : MemLp (fun p : α × β => f p.1 * g p.2) 2 (μ.prod ν) := by
  have mf := (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν))
  have mg := (Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν))
  have := ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)).mul_prod ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g))
  refine (memLp_two_iff_integrable_sq_norm (f := fun p : α × β => f p.1 * g p.2) (mf.mul mg)).mpr (this.congr (Eventually.of_forall fun p => ?_))
  show ‖f p.1‖ ^ 2 * ‖g p.2‖ ^ 2 = ‖f p.1 * g p.2‖ ^ 2
  rw [norm_mul, mul_pow]

theorem tensor_inner {β : Type} [MeasurableSpace β] (ν : Measure β) [SFinite ν] (f f' : Lp ℂ 2 μ) (g g' : Lp ℂ 2 ν) : ⟪(tensor μ ν f g).toLp _, (tensor μ ν f' g').toLp _⟫_ℂ = ⟪f, f'⟫_ℂ * ⟪g, g'⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_prod_mul]
  refine integral_congr_ae ?_
  filter_upwards [(tensor μ ν f g).coeFn_toLp, (tensor μ ν f' g').coeFn_toLp] with p a b
  rw [a, b]
  simp only [RCLike.inner_apply, map_mul]; ring

/-- For any number of places there is a space in which the products of their states lie. -/
theorem exists_many : ∀ n : ℕ, ∃ (β : Type) (_ : MeasurableSpace β) (ν : Measure β) (_ : SFinite ν) (τ : (Fin n → Lp ℂ 2 μ) → Lp ℂ 2 ν), ∀ f g, ⟪τ f, τ g⟫_ℂ = ∏ x, ⟪f x, g x⟫_ℂ
  | 0 => by
    refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance, fun _ => (memLp_const (1 : ℂ)).toLp _, fun f g => ?_⟩
    rw [Finset.univ_eq_empty, Finset.prod_empty, inner_self_eq_norm_sq_to_K, Lp.norm_toLp, eLpNorm_const _ two_ne_zero (NeZero.ne _)]
    simp
  | n + 1 => by
    obtain ⟨β, i, ν, s, τ, h⟩ := exists_many n
    refine ⟨α × β, inferInstance, μ.prod ν, inferInstance, fun f => (tensor μ ν (f 0) (τ fun x => f x.succ)).toLp _, fun f g => ?_⟩
    rw [tensor_inner, h, Fin.prod_univ_succ]

/-- **The product of the places exists**, for any finite number of places and for each space `K` of states with square-integrable wave functions. -/
theorem exists_product {X : Type} [Fintype X] (K : Submodule ℂ (Lp ℂ 2 μ)) : ∃ (β : Type) (_ : MeasurableSpace β) (ν : Measure β) (J : Submodule ℂ (Lp ℂ 2 ν)) (τ : (X → K) → J), IsClosed (J : Set (Lp ℂ 2 ν)) ∧ Product τ := by
  obtain ⟨β, i, ν, s, τ, h⟩ := exists_many μ (Fintype.card X)
  let e := (Fintype.equivFin X).symm
  let σ : (X → K) → Lp ℂ 2 ν := fun f => τ fun x => (f (e x) : Lp ℂ 2 μ)
  let R := Submodule.span ℂ (Set.range σ)
  have mem : ∀ f, σ f ∈ R.topologicalClosure := fun f => R.le_topologicalClosure (Submodule.subset_span ⟨f, rfl⟩)
  refine ⟨β, i, ν, R.topologicalClosure, fun f => ⟨σ f, mem f⟩, R.isClosed_topologicalClosure, fun f g => ?_, fun y => ?_⟩
  · show ⟪τ _, τ _⟫_ℂ = _
    rw [h]; exact Fintype.prod_equiv e _ _ fun x => rfl
  · rw [Metric.mem_closure_iff]
    intro ε ε0
    obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.mp (show (y : Lp ℂ 2 ν) ∈ closure (R : Set _) from y.2) ε ε0
    refine ⟨⟨z, R.le_topologicalClosure hz⟩, ?_, hd⟩
    refine Submodule.span_induction (p := fun z hz => (⟨z, R.le_topologicalClosure hz⟩ : R.topologicalClosure) ∈ Submodule.span ℂ (Set.range fun f => (⟨σ f, mem f⟩ : R.topologicalClosure))) ?_ (Submodule.zero_mem _) (fun a b _ _ ha hb => Submodule.add_mem _ ha hb) (fun c a _ ha => Submodule.smul_mem _ c ha) hz
    rintro _ ⟨f, rfl⟩
    exact Submodule.subset_span ⟨f, rfl⟩

#print axioms exists_product
end Room

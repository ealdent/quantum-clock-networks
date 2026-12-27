import Frontiers.path_capacity.extensions.OrderedMoments

/-! Exact sampling is preserved by real linear combinations. -/
namespace PathMoments
open Set MeasureTheory Module Finset
noncomputable section

variable {T : Type} [MeasurableSpace T] {μ : Measure T} {n : ℕ}
variable {t : Fin n → T} {p : Fin n → ℝ} {f g : T → ℝ}

structure Match (μ : Measure T) (t : Fin n → T) (p : Fin n → ℝ) (f : T → ℝ) : Prop where
  integrable : Integrable f μ
  exact_sum : (∑ i, p i * f (t i)) = ∫ x, f x ∂μ

theorem Match.sub (a : Match μ t p f) (b : Match μ t p g) :
    Match μ t p (fun x => f x - g x) := by
  refine ⟨a.integrable.sub b.integrable,?_⟩
  simp only [mul_sub,sum_sub_distrib,a.exact_sum,b.exact_sum,
    integral_sub a.integrable b.integrable]

theorem Match.add (a : Match μ t p f) (b : Match μ t p g) :
    Match μ t p (fun x => f x + g x) := by
  refine ⟨a.integrable.add b.integrable,?_⟩
  simp only [mul_add,sum_add_distrib,a.exact_sum,b.exact_sum,
    integral_add a.integrable b.integrable]

theorem Match.const [IsProbabilityMeasure μ] (sp : ∑ i, p i = 1) (r : ℝ) :
    Match μ t p (fun _ => r) := by
  exact ⟨integrable_const _,by simp [← Finset.sum_mul,sp]⟩

theorem Match.halve (a : Match μ t p f) : Match μ t p (fun x => f x / 2) := by
  refine ⟨a.integrable.div_const _,?_⟩
  simp only [← mul_div_assoc,← Finset.sum_div,a.exact_sum,integral_div]

theorem Match.sum {I : Type} [Fintype I] {v : I → T → ℝ}
    (h : ∀ i, Match μ t p (v i)) :
    Match μ t p (fun x => ∑ i, v i x) := by
  refine ⟨integrable_finset_sum _ (fun i _ => (h i).integrable),?_⟩
  simp only [Finset.mul_sum]
  rw [sum_comm,integral_finset_sum _ (fun i _ => (h i).integrable)]
  exact sum_congr rfl fun i _ => (h i).exact_sum

theorem Match.coord {I : Type} [Fintype I] {v : T → I → ℝ} (i : I) (u : Integrable v μ)
    (a : (∑ j, p j • v (t j)) = ∫ x, v x ∂μ) :
    Match μ t p (fun x => v x i) := by
  let e : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  refine ⟨e.integrable_comp u,?_⟩
  have k := congrArg e a
  rw [map_sum,← e.integral_comp_comm u] at k
  simpa only [map_smul,smul_eq_mul] using k

end
end PathMoments

import ModularTime.BackOuter

noncomputable section
namespace ModularTime.ReturnTest
open Set Filter Submodule
open scoped InnerProductSpace ComplexConjugate Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {I : Type*} [Fintype I]

theorem finite_vanish [FiniteDimensional ℂ H] (v : I → H) (a : I → ℝ) (x : H)
    (h : ∑ i, a i * ∑ k, a k * ‖⟪v i,v k⟫_ℂ‖^2 = 0) :
    block v a x = 0 := by
  let e := stdOrthonormalBasis ℂ H
  rw [← trace_square] at h
  have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h
  have he (i) : block v a (e i) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    (ht i (Finset.mem_univ i)))
  rw [← e.sum_repr x,map_sum]
  simp [he]

theorem vanish (v : I → H) (a : I → ℝ) (x : H)
    (h : ∑ i, a i * ∑ k, a k * ‖⟪v i,v k⟫_ℂ‖^2 = 0) :
    ∑ i, a i • outer (v i) x = 0 := by
  let M := span ℂ (insert x (range v))
  letI : FiniteDimensional ℂ M := Module.Finite.span_of_finite ℂ ((finite_range v).insert x)
  let u : I → M := fun i => ⟨v i,subset_span (mem_insert_of_mem _ (mem_range_self i))⟩
  let y : M := ⟨x,subset_span (mem_insert _ _)⟩
  have e := finite_vanish u a y h
  rw [block_at] at e
  have b := congrArg M.subtype e
  rw [map_sum,map_zero] at b
  simp only [Complex.coe_smul] at b
  exact b

end ModularTime.ReturnTest


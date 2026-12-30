import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Compactness.Lindelof

/-! A dimension bound for exceptional schedules. An injective strict
derivative makes a map locally preserve lower bounds on dimension. -/
namespace ModularTime.Dates
open MeasureTheory Set Filter Topology Metric Module TopologicalSpace
open scoped ENNReal NNReal
noncomputable section
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable {n : ℕ}

theorem patch (f : P → P) (S : Set P) (x : P)
    (h : ∃ D : P →L[ℝ] P, HasStrictFDerivAt f D x ∧ Function.Injective D) :
    ∃ U ∈ 𝓝 x, dimH (S ∩ U) ≤ dimH (f '' S) := by
  obtain ⟨D,d,k⟩ := h
  have a : Function.Injective D.toLinearMap := k
  let e := (LinearEquiv.ofBijective D.toLinearMap ⟨a,LinearMap.injective_iff_surjective.mp a⟩
    ).toContinuousLinearEquiv
  have b : HasStrictFDerivAt f e.toContinuousLinearMap x := d
  obtain ⟨U,u,o,v⟩ := b.approximates_deriv_on_open_nhds
  have q := v.antilipschitz (e.subsingleton_or_nnnorm_symm_pos.imp id fun l =>
    NNReal.half_lt_self ((inv_pos.mpr l).ne'))
  refine ⟨U,o.mem_nhds u,?_⟩
  let T := (Subtype.val : U → P) ⁻¹' S
  have eq : dimH T = dimH (S ∩ U) := by
    rw [← isometry_subtype_coe.dimH_image T]
    simp [T,image_preimage_eq_inter_range]
  rw [← eq]
  apply (q.le_dimH_image T).trans
  apply dimH_mono
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨z.val,hz,rfl⟩

theorem chart (f : P → P) (S : Set P)
    (h : ∀ x ∈ S, ∃ D : P →L[ℝ] P, HasStrictFDerivAt f D x ∧ Function.Injective D) :
    dimH S ≤ dimH (f '' S) := by
  choose! U hU e using fun x hx => patch f S x (h x hx)
  obtain ⟨V,w,k,g⟩ := IsLindelof.of_coe.elim_nhds_subcover U hU
  have y : S ⊆ ⋃ t ∈ V, S ∩ U t := by
    rw [← inter_iUnion₂]
    exact subset_inter (Subset.refl _) g
  apply (dimH_mono y).trans
  rw [dimH_bUnion w]
  exact iSup_le fun t => iSup_le fun ht => e t (k t ht)

theorem null_of_fewer {S : Set (Fin n → ℝ)} {k : ℕ}
    (h : dimH S ≤ k) (lt : k < n) : volume S = 0 := by
  have kn : (k:ℝ≥0∞) < ((Fintype.card (Fin n):ℝ≥0):ℝ≥0∞) := by
    rw [Fintype.card_fin,ENNReal.coe_natCast]
    exact_mod_cast lt
  have q := hausdorffMeasure_of_dimH_lt (h.trans_lt kn)
  rw [NNReal.coe_natCast,hausdorffMeasure_pi_real] at q
  exact q

end
end ModularTime.Dates

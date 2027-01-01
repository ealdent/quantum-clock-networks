import SliceMeanBase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Spatial separation on the 2π-periodic lift -/
noncomputable section
namespace ADM.Slice

open Filter Set
open scoped Topology Real

/-- At a periodic coincidence a positive shift of arbitrarily small size already
separates the zeroth coordinate. -/
theorem separated_dense (y : X) :
    Dense {x : X | ∃ k : Fin 3, Real.cos (x k - y k) ≠ 1} := by
  intro x
  by_cases h : Real.cos (x 0 - y 0) = 1
  · refine Metric.mem_closure_iff.mpr ?_
    intro ε he
    let r := min (ε / 2) π
    have hr : 0 < r := lt_min (half_pos he) Real.pi_pos
    refine ⟨x + (fun _ => r), ⟨0, ?_⟩, ?_⟩
    · have hs : Real.sin (x 0 - y 0) = 0 := Real.sin_eq_zero_iff_cos_eq.mpr (Or.inl h)
      have hl := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (min_le_right (ε/2) π) hr
      rw [Real.cos_zero] at hl
      change Real.cos (x 0 + r - y 0) ≠ 1
      rw [add_sub_right_comm, Real.cos_add, hs, h, one_mul, zero_mul, sub_zero]
      exact hl.ne
    · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, pi_norm_const, Real.norm_eq_abs,
        abs_of_pos hr]
      exact (min_le_left _ _).trans_lt (half_lt_self he)
  · exact subset_closure ⟨0, h⟩

theorem DenseReads.of_periodic {A : Type*} [NormedRing A] {ι : Type*}
    {R : ι → ℝ → X → A} {t : ℝ}
    (h : ∀ i j x y, (∃ k : Fin 3, Real.cos (x k - y k) ≠ 1) →
      ∀ᶠ s in 𝓝 t, Commute (R i t x) (R j s y)) : DenseReads R t :=
  DenseReads.of_separated separated_dense h

#print axioms separated_dense
#print axioms DenseReads.of_periodic

end ADM.Slice

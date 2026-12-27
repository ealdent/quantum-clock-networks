import Frontiers.path_capacity.extensions.Heralding

/-! All achievable success probabilities form a closed interval whose right endpoint is the reciprocal of the largest eigenvalue. -/
namespace RemoteTime
open PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ} {J : Type} [Fintype J] [DecidableEq J]

variable (C : Clock d) (μ : Measure Interval) [IsProbabilityMeasure μ]

theorem best_rate : ∃ a : C.active,
    let largest := (positive C μ Set.univ).isHermitian.eigenvalues a
    (1 ≤ largest ∧ largest ≤ (C.active.card:ℝ)) ∧
    ∀ q, possibleAt C μ q ↔ 0 ≤ q ∧ q ≤ 1/largest := by
  let f := (positive C μ Set.univ).isHermitian.eigenvalues
  have x : Nonempty C.active := (nonempty C).to_subtype
  obtain ⟨a,_,m⟩ := univ.exists_max_image f univ_nonempty
  have k : 0 < (C.active.card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty C)
  have low : 1 ≤ f a := by
    have u := sum_le_sum (s := univ) m
    rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at u
    have t : (∑ i, f i) = (C.active.card:ℝ) := spectrum_sum C μ
    nlinarith
  have z (i) : 0 ≤ f i := (positive C μ Set.univ).eigenvalues_nonneg _
  have high := (single_le_sum (fun i _ => z i) (mem_univ a)).trans_eq (spectrum_sum C μ)
  refine ⟨a,⟨low,high⟩,fun q => ?_⟩
  rw [filter_iff,fits,gain_iff (positive C μ Set.univ).isHermitian,
    le_div_iff₀ (show 0 < f a by linarith)]
  exact ⟨fun h => ⟨h.1,h.2 a⟩,fun h =>
    ⟨h.1,fun i => (mul_le_mul_of_nonneg_left (m i (mem_univ i)) h.1).trans h.2⟩⟩

end
end RemoteTime

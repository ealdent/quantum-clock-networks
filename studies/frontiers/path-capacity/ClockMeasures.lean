import Frontiers.path_capacity.extensions.OptimalClock

/-! A positive continuous density defines a positive countably additive operator measure. Integrals are taken in each matrix entry. -/
namespace RemoteTime
open PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ} {J : Type} [Fintype J]

/-- Entrywise integral over an arbitrary event on the date line. -/
def weight (μ : Measure Interval) (F : Interval → CMat J) (s : Set Interval) : CMat J :=
  Matrix.of fun a b => ∫ t in s, F t a b ∂μ

variable (μ : Measure Interval) [IsProbabilityMeasure μ]
  (F : Interval → CMat J) (s : Set Interval)

theorem exchange (g : J → J → Interval → ℂ) (h : ∀ i j, Continuous (g i j)) :
    (∫ t in s, ∑ i, ∑ j, g i j t ∂μ) = ∑ i, ∑ j, ∫ t in s, g i j t ∂μ := by
  have p (i) : Continuous (fun t => ∑ j, g i j t) :=
    continuous_finset_sum _ (fun j _ => h i j)
  rw [integral_finset_sum _ (fun i _ => (sum_exists μ (p i)).integrableOn)]
  apply sum_congr rfl
  intro i _
  exact integral_finset_sum _ (fun j _ => (sum_exists μ (h i j)).integrableOn)

theorem integral_ps (c : Continuous F) (h : ∀ t, (F t).PosSemidef) :
    (weight μ F s).PosSemidef := by
  constructor
  · apply IsHermitian.ext
    intro i j
    simp only [weight,Matrix.of_apply,Complex.star_def,← integral_conj]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => (h t).1.apply i j)
  intro v
  have p : 0 ≤ ∫ t in s, star v ⬝ᵥ (F t *ᵥ v) ∂μ :=
    integral_nonneg (fun t => (h t).2 v)
  let g := fun i j (t : Interval) => (star v) i * (F t i j * v j)
  have b (i j) : Continuous (g i j) :=
    continuous_const.mul ((c.matrix_elem i j).mul continuous_const)
  simp only [dotProduct,mulVec,Finset.mul_sum] at p
  change 0 ≤ ∫ t in s, ∑ i, ∑ j, g i j t ∂μ at p
  rw [exchange μ s g b] at p
  simp only [g,integral_const_mul,integral_mul_const] at p
  simpa only [dotProduct,mulVec,Finset.mul_sum,weight,Matrix.of_apply] using p

omit [Fintype J] in
theorem additive (c : Continuous F) (B : ℕ → Set Interval)
    (meas : ∀ n, MeasurableSet (B n)) (disj : Pairwise fun i j => Disjoint (B i) (B j))
    (a b : J) :
    HasSum (fun n => weight μ F (B n) a b) (weight μ F (⋃ n, B n) a b) :=
  hasSum_integral_iUnion meas disj (sum_exists μ (c.matrix_elem a b)).integrableOn

end
end RemoteTime

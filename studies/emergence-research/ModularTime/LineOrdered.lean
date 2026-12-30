import ModularTime.LinePairs

noncomputable section
namespace ModularTime.HiddenLine
open Set Real Filter
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {K X S : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

variable {D : Table X K} {H' S' : Type*}
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
  {R : Realization D H} {R' : Realization D H'}

/-- Uniform near-saturation controls the distance between any two
hidden directions. No stationarity or dimension promise is used. -/
theorem diameter {δ : ℝ} (h : 1-δ ∈ lowerBounds (averages (kernel R.h)))
    (i j : X) : ‖R.h i - R.h j‖^2 ≤ 4*δ := by
  rw [averages_eq] at h
  have y : (2⁻¹:ℝ) • R.h i + (2⁻¹:ℝ) • R.h j ∈ convexHull ℝ (range R.h) :=
    convex_convexHull ℝ _ (subset_convexHull ℝ _ (mem_range_self i))
      (subset_convexHull ℝ _ (mem_range_self j))
      (show (0:ℝ) ≤ 2⁻¹ by norm_num) (by norm_num) (by norm_num)
  have b : 1-δ ≤ ‖(2⁻¹:ℝ) • R.h i + (2⁻¹:ℝ) • R.h j‖^2 := h (mem_image_of_mem _ y)
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
      R.normalized,R.normalized,Real.norm_of_nonneg (by norm_num)] at b
  rw [norm_sub_sq_real,R.normalized,R.normalized]
  linarith

theorem one (h : 1 ∈ lowerBounds (averages (kernel R.h))) (i j : X) : R.h i = R.h j := by
  have y := diameter (R := R) (δ := 0) (by simpa using h) i j
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith

namespace Realization

def answer (R : Realization D H) (x : X × Bool) (u : H) :=
  if x.2 then R.P x.1 u else u-R.P x.1 u

/-- Apply the listed questions in reading order, without renormalizing. -/
def history (R : Realization D H) (l : List (X × Bool)) :=
  l.foldl (fun u x => R.answer x u) (R.W D.g)

end Realization

theorem word (f : ∀ i j, R.h i = R.h j) (g : ∀ i j, R'.h i = R'.h j)
    (i : X) (l : List (X × Bool)) : Coupled R R' i (R.history l) (R'.history l) := by
  induction l using List.reverseRecOn with
  | nil => exact Coupled.visible i D.g
  | append_singleton l x ih =>
    have b := ih.move (f i x.1) (g i x.1)
    have z : Coupled R R' x.1 (R.history (l++[x])) (R'.history (l++[x])) := by
      simp only [Realization.history,List.foldl_append,List.foldl_cons,List.foldl_nil,
        Realization.answer]
      split
      · exact b.project
      · exact b.sub b.project
    exact z.move (f _ i) (g _ i)

/-- Complete agreement on all binary strings in the extremal case.
Even the second realization need not be a covariant clock. -/
theorem ordered [TopologicalSpace X] (a : R.fourth = R'.fourth)
    (dense : ∀ s, Dense {t | D.active s t}) (f : Continuous R.h) (g : Continuous R'.h)
    (h : 1 ∈ lowerBounds (averages (kernel R.h))) (l : List (X × Bool)) :
    ‖R.history l‖^2 = ‖R'.history l‖^2 := by
  have p := R.agree R' a dense f g
  have q := h
  rw [p] at q
  cases isEmpty_or_nonempty X with
  | inl e =>
    cases l with
    | nil => simp [Realization.history]
    | cons x xs => exact (e.false x.1).elim
  | inr e =>
    obtain ⟨x⟩ := e
    exact (word (one h) (one q) x l).norm

end ModularTime.HiddenLine


import Frontiers.path_capacity.extensions.SelectedEquality

/-! No averaging loophole. When the only maximizing pairs are opposite endpoints, an unrestricted Borel prior achieving the same average is deterministic in each class. -/
namespace ChosenDate
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead DateBit

variable (μ ν : Measure Interval) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem isolated (f : Interval → ℝ) (c : Continuous f) (p : ∀ t, 0 ≤ f t)
    (z : (∫ t, f t ∂μ) = 0) {a : Interval} (n : ∀ t, f t = 0 → t = a) :
    μ = Measure.dirac a := by
  have u := (integral_eq_zero_iff_of_nonneg p (sum_exists μ c)).mp z
  apply concentrated
  intro g
  have v : g =ᵐ[μ] fun _ => g a := by
    filter_upwards [u] with t h using congrArg g (n t h)
  rw [integral_congr_ae v]
  simp

theorem only_other {a b t : Interval} (z : |b.val-a.val| = 1)
    (k : |b.val-t.val| = 1) : t = a := by
  have n : start ≠ finish := by
    intro e
    have u : (0:ℝ) = 1 := congrArg Subtype.val e
    norm_num at u
  rcases opposite z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases opposite k with ⟨r,_⟩|⟨r,_⟩ <;> first | exact r | grind

theorem distribution (f : Interval → ℝ) (c : Continuous f) (r : ℝ)
    (b : ∀ x y, f x - f y ≤ r) (k : ∀ x y, r ≤ f x - f y → |y.val-x.val| = 1)
    (e : r ≤ (∫ t, f t ∂μ) - ∫ t, f t ∂ν) :
    ∃ x y : Interval, μ = Measure.dirac x ∧ ν = Measure.dirac y ∧ r ≤ f x - f y := by
  obtain ⟨x,p⟩ := exists_integral_le (sum_exists μ c)
  obtain ⟨y,t⟩ := exists_le_integral (sum_exists ν c)
  have w : r ≤ f x - f y := by linarith only [p,t,e]
  have m := k x y w
  have a := b x y
  refine ⟨x,y,?_,?_,w⟩
  · apply isolated μ (fun i => r+f y-f i) (by fun_prop)
      (fun i => by linarith only [b i y])
    · rw [integral_sub (integrable_const _) (sum_exists μ c)]
      simp
      linarith only [e,t,a,p]
    intro i h
    exact only_other m (k i y (by linarith only [h]))
  apply isolated ν (fun i => f i-(f x-r)) (by fun_prop)
    (fun i => by linarith only [b x i])
  · rw [integral_sub (sum_exists ν c) (integrable_const _)]
    simp
    linarith only [e,t,a,p]
  intro i h
  rw [abs_sub_comm] at m
  apply only_other m
  rw [abs_sub_comm]
  exact k x i (by linarith only [h])

end
end ChosenDate

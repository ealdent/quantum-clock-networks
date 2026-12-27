import Frontiers.path_capacity.extensions.OrbitOverlap

/-! The usual centered energy variance, and a nonnegative sum for
the squared sine of the angle between two readings. -/
namespace PathClock
open Real Matrix SignalInfo SignalRead PathMoments PathCode Finset Filter Topology
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Clock
variable {d : ℕ} (C : Clock d)

def mean := ∑ i, C.p i * C.energy i
def variance := ∑ i, C.p i * (C.energy i - C.mean)^2
def spread := Real.sqrt C.variance

theorem variance_pos : 0 ≤ C.variance :=
  sum_nonneg fun i _ => mul_nonneg (C.pos i) (sq_nonneg _)

theorem centered : ∑ i, C.p i * (C.energy i - C.mean) = 0 := by
  simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul,C.total,one_mul]
  exact sub_self _

theorem two_draws : (∑ i, ∑ j, 2 * (C.p i*C.p j) * ((C.energy j-C.energy i)/2)^2) =
    C.variance := by
  let g := fun i => C.energy i - C.mean
  have v : ∑ i, C.p i * g i ^ 2 = C.variance := rfl
  have h : ∑ i, C.p i * g i = 0 := C.centered
  have e (i j) : 2*(C.p i*C.p j)*((C.energy j-C.energy i)/2)^2 =
      C.p i * (C.p j * g j ^ 2) / 2 + C.p i * g i ^ 2 * C.p j / 2 -
        (C.p i * g i) * (C.p j * g j) := by unfold g;ring
  simp only [e,sum_sub_distrib,sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,
    h,v,C.total,mul_zero,mul_one,sub_zero,← Finset.sum_mul,one_mul]
  ring

theorem sine_squared (s : ℝ) : sin (C.distance s) ^ 2 =
    ∑ i, ∑ j, 2 * (C.p i*C.p j) * sin ((C.energy j-C.energy i)*s/2)^2 := by
  have one : (∑ i, ∑ j, C.p i * C.p j) = 1 := by
    simp only [← Finset.mul_sum,C.total,mul_one]
  rw [sin_sq,distance,cos_arccos ((by norm_num : (-1:ℝ) ≤ 0).trans (norm_nonneg _))
    (C.size s),C.pair_sum]
  nth_rw 1 [← one]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  have k (x : ℝ) : cos x = 1 - 2 * sin (x/2)^2 := by
    linarith [sin_sq_add_cos_sq (x/2),show cos x = 2*cos (x/2)^2-1 by
      rw [← cos_two_mul,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]]
  rw [k]
  ring

end Clock
end
end PathClock

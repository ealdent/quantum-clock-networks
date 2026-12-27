import Frontiers.path_capacity.extensions.CosineSupport

/-! The centered return amplitude dominates a quadratic tangent bound. Equality is termwise on the occupied spectrum, with no regularity assumption on the date law. -/
namespace ChosenDate
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead DateBit

variable (C : Clock d)

def projection (s : ℝ) := ∑ i, C.p i * cos ((C.energy i - C.mean)*s)

theorem cosine (s : ℝ) : projection C s ≤ cos (C.distance s) := by
  have a : (star (wave (C.mean*s))*C.amplitude s).re = projection C s := by
    rw [Clock.amplitude,Finset.mul_sum,Complex.re_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_left_comm, wave_difference,Complex.re_ofReal_mul,wave_re,sub_mul]
  rw [← a,Clock.distance,cos_arccos (by linarith [norm_nonneg (C.amplitude s)]) (C.size s)]
  exact (Complex.re_le_norm _).trans (by rw [norm_mul,norm_star,wave_norm,one_mul])

theorem expanded (x s : ℝ) :
    (∑ i, C.p i * supporting x ((C.energy i-C.mean)*s)) =
      projection C s + gain x / 2 * (C.spread*s)^2 := by
  have e (i) : C.p i * supporting x ((C.energy i-C.mean)*s) =
      C.p i * cos ((C.energy i-C.mean)*s) +
      (gain x/2 * s^2) * (C.p i * (C.energy i-C.mean)^2) := by unfold supporting;ring
  simp only [e,sum_add_distrib,← Finset.mul_sum,projection,Clock.spread,
    mul_pow,sq_sqrt C.variance_pos]
  unfold Clock.variance
  ring

variable {C} {x s : ℝ}

theorem floor (h : 0 < x) (v : x ≤ π/2) :
    supporting x x ≤ projection C s + gain x / 2 * (C.spread*s)^2 := by
  rw [← expanded]
  have a := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left
    (tangent h v ((C.energy i-C.mean)*s)) (C.pos i))
  rwa [← Finset.sum_mul,C.total,one_mul] at a

theorem supported (h : 0 < x) (v : x ≤ π/2)
    (a : projection C s + gain x / 2 * (C.spread*s)^2 ≤ supporting x x)
    (i : Fin d) (p : 0 < C.p i) : |(C.energy i-C.mean)*s| = x := by
  have m := sum_eq_sum_iff_of_le (s:=univ) (fun j _ => mul_le_mul_of_nonneg_left
    (tangent h v ((C.energy j-C.mean)*s)) (C.pos j))
  rw [← Finset.sum_mul,C.total,one_mul,expanded] at m
  have w := m.mp (le_antisymm (floor h v) a) i (mem_univ i)
  by_contra n
  exact (mul_lt_mul_of_pos_left (away h v n) p).ne w

end
end ChosenDate

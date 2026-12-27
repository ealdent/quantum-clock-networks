import Frontiers.path_capacity.extensions.CosineMoment

/-! A pure fixed-Hamiltonian sender reaching the distance limit uses the whole interval and only the two offsets ±L about the mean. -/
namespace ChosenDate
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead DateBit

variable {C : Clock d} {x s : ℝ}

def fixedGap (C : Clock d) (x : ℝ) : Prop :=
  ∀ i j, 0 < C.p i → 0 < C.p j → C.energy i ≠ C.energy j →
    |(C.energy j-C.energy i)/2| = x

theorem same_size (h : 0 < x)
    (e : ∀ i, 0 < C.p i → |C.energy i-C.mean| = x) : fixedGap C x := by
  intro i j a b n
  rw [abs_eq h.le]
  rcases (abs_eq h.le).mp (e i a) with u|u <;> rcases (abs_eq h.le).mp (e j b) with w|w
  · exact (n (by linarith)).elim
  · right;linarith
  · left;linarith
  exact (n (by linarith)).elim

/-- Equality for an unfiltered sender. No lower bound on energy gaps is assumed. -/
theorem fastest (h : 0 < x) (v : x ≤ π/2) (b : C.spread ≤ x) (u : |s| ≤ 1)
    (e : sin x ≤ sin (C.distance s)) :
    C.spread = x ∧ |s| = 1 ∧ fixedGap C x := by
  have l : 0 ≤ C.distance s := arccos_nonneg _
  have m : C.distance s ≤ π/2 := arccos_le_pi_div_two.mpr (norm_nonneg _)
  have t : x ≤ C.distance s := by
    by_contra! y
    exact (not_lt.mpr e) (strictMonoOn_sin ⟨by linarith [pi_pos],m⟩
      ⟨by linarith [pi_pos],v⟩ y)
  have r := (cosine C s).trans (cos_le_cos_of_nonneg_of_le_pi h.le
    (by linarith [pi_pos]) t)
  have p : 0 ≤ C.spread := sqrt_nonneg _
  have w : |C.spread*s| ≤ x := by
    rw [abs_mul,abs_of_nonneg p]
    exact (mul_le_of_le_one_right p u).trans b
  have z : |C.spread*s| = x := by
    apply w.eq_or_lt.resolve_right
    intro y
    have a : (C.spread*s)^2 < x^2 := sq_lt_sq.mpr (by rwa [abs_of_pos h])
    have g := mul_lt_mul_of_pos_left a (half_pos (gain_pos h v))
    exact (not_lt.mpr (floor h v)) (add_lt_add_of_le_of_lt r g)
  have f := supported h v (C:=C) (s:=s) (by
    rw [← sq_abs (C.spread*s),z,supporting]
    exact add_le_add_right r _)
  rw [abs_mul,abs_of_nonneg p] at z
  have eq : C.spread = x :=
    b.antisymm (z ▸ mul_le_of_le_one_right p u)
  rw [eq] at z
  have dur : |s| = 1 := mul_left_cancel₀ h.ne' (z.trans (mul_one x).symm)
  refine ⟨eq,dur,same_size h ?_⟩
  intro i a
  simpa only [abs_mul,dur,mul_one] using f i a

end
end ChosenDate

import Frontiers.path_capacity.extensions.SelectedRates

/-! Strict supporting parabola for the cosine. Equality in the sender speed bound will require both occupied offsets from the mean to have the same magnitude. -/
namespace ChosenDate
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead DateBit

variable {x : ℝ}

def supporting (x y : ℝ) := cos y + gain x / 2 * y^2

theorem slope (x y : ℝ) : deriv (supporting x) y = y*gain x - sin y := by
  have k := (Real.hasDerivAt_cos y).add (((hasDerivAt_id' y).pow 2).const_mul (gain x/2))
  change HasDerivAt (supporting x) _ y at k
  rw [k.deriv]
  norm_num
  ring

theorem left (v : x ≤ π/2) :
    StrictAntiOn (supporting x) (Set.Icc 0 x) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (by unfold supporting;fun_prop)
  rw [interior_Icc]
  intro y hy
  have w := mul_lt_mul_of_pos_left (gain_falls hy.1 hy.2 v) hy.1
  rw [show gain y = sin y/y from rfl,mul_div_cancel₀ _ hy.1.ne'] at w
  rw [slope]
  exact sub_neg.mpr w

theorem right (h : 0 < x) (v : x ≤ π/2) :
    StrictMonoOn (supporting x) (Set.Ici x) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (by unfold supporting;fun_prop)
  rw [interior_Ici]
  intro y hy
  have a : x < y := hy
  have w := strict_cap h v (t:=1) (by norm_num) (a.trans_le (le_abs_self y))
  rw [mul_one,abs_of_pos (h.trans a)] at w
  rw [slope]
  exact sub_pos.mpr ((le_abs_self _).trans_lt w)

theorem away (h : 0 < x) (v : x ≤ π/2) {y : ℝ} (n : |y| ≠ x) :
    supporting x x < supporting x y := by
  have z : supporting x |y| = supporting x y := by simp [supporting]
  rw [← z]
  rcases lt_or_gt_of_ne n with l|l
  · exact left v ⟨abs_nonneg _,l.le⟩ ⟨h.le,le_rfl⟩ l
  exact right h v (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr l.le) l

theorem tangent (h : 0 < x) (v : x ≤ π/2) (y : ℝ) : supporting x x ≤ supporting x y := by
  by_cases n : |y| = x
  · have z : supporting x |y| = supporting x y := by simp [supporting]
    exact (n ▸ z : supporting x x = supporting x y).le
  exact (away h v n).le

end
end ChosenDate

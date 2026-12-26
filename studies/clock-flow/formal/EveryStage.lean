import ClockFlow.PathEnds
import ClockFlow.OccupiedStages

/-! No intervening stage of the optimal clock is dark. -/
noncomputable section
namespace ClockFlow.Distance
open Finset Real
variable {m : ℕ} {t s : ℝ}

def baseMode (m : ℕ) : LineSpace m := coord 1 fun _ => 0

theorem base_eigen (m : ℕ) (t : ℝ) : lineOp m t (baseMode m) = t • baseMode m := by
  ext i
  cases i <;> simp [lineOp,baseMode,coord]

theorem split_inner (x y : LineSpace m) :
    inner ℝ x y = x none * y none + ∑ i, x (some i) * y (some i) := by
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fintype.sum_option]
  simp [Pi.star_apply]

theorem exceptional (ht : 1 < t) (x : LineSpace m)
    (e : inner ℝ x (lineOp m t x) = t * inner ℝ x x) (i : Fin (m+1)) : x (some i) = 0 := by
  have p (j : Fin (m+1)) : 0 < t-grid j := sub_pos.mpr ((abs_le.mp (grid_band j)).2.trans_lt ht)
  have a : ∑ j : Fin (m+1), (t-grid j) * x (some j)^2 = 0 := by
    rw [split_inner,split_inner] at e
    have f (j : Option (Fin (m+1))) : lineOp m t x j = j.elim t grid * x j := rfl
    simp only [f,Option.elim_none,
      Option.elim_some,mul_add,mul_sum] at e
    calc
      _ = (∑ j, t * (x (some j) * x (some j))) -
          ∑ j, x (some j) * (grid j * x (some j)) := by
            rw [← sum_sub_distrib]
            apply sum_congr rfl
            intro j _
            ring
      _ = 0 := by linear_combination -e
  have b := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (p j).le (sq_nonneg _))).mp a i (mem_univ _)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp b).resolve_left (p i).ne')

theorem every_stage (hm : 0 < m) (ht : 1 < t) (hs : s ≠ 0) (i : Fin (m+1+1)) :
    inner ℝ (stage (lineOp m t) (start m t s) i) (baseMode m) ≠ 0 := by
  apply (sharp hm ht hs).occupied (line_dim m) (base_eigen m t)
  · simp [split_inner,start,coord,baseMode]
  intro x e z
  have a := exceptional ht x e
  rw [split_inner] at z ⊢
  simp only [a,zero_mul,sum_const_zero,add_zero] at z ⊢
  exact z

end ClockFlow.Distance

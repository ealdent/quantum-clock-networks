import Compared

/- **Comparisons along a route.** A clock can be compared with another one directly, or through any list of clocks in between. This page bounds the difference by what the steps of the route lose. -/
namespace Detours
open scoped InnerProductSpace
open Compared

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι] {u : ι → ι → V →L[ℂ] V}

/-- Compare clock `j` with clock `k` through the clocks of the list: first with the head of the list, then onward, at last with `k`. -/
noncomputable def via (u : ι → ι → V →L[ℂ] V) (k : ι) : List ι → ι → V →L[ℂ] V
  | [], j => u k j
  | i :: p, j => via u k p i * u i j

/-- What the steps of the route lose of the state `w`, as a sum of lengths. The last step to `k` is not counted. -/
noncomputable def lost (u : ι → ι → V →L[ℂ] V) : List ι → ι → V → ℝ
  | [], _, _ => 0
  | i :: p, j, w => √(‖w‖ ^ 2 - ‖u i j w‖ ^ 2) + lost u p i (u i j w)

/-- **A route differs from the direct comparison by at most what its steps lose.** This holds for every route, every state and every sound set of comparisons. With `k = j` it bounds how much a loop fails to close. -/
theorem route [DecidableEq ι] (h : Sound u) (k : ι) (p : List ι) (j : ι) (w : V) : ‖u k j w - via u k p j w‖ ≤ lost u p j w := by
  induction p generalizing j w with
  | nil => simp [via, lost]
  | cons i p ih =>
    have a : ‖u k j w - u k i (u i j w)‖ ≤ √(‖w‖ ^ 2 - ‖u i j w‖ ^ 2) := Real.le_sqrt_of_sq_le (h.price i j k w)
    have b := ih i (u i j w)
    have e : u k j w - via u k (i :: p) j w = (u k j w - u k i (u i j w)) + (u k i (u i j w) - via u k p i (u i j w)) := by
      rw [via, ContinuousLinearMap.mul_apply]
      abel
    rw [e, lost]
    exact (norm_add_le _ _).trans (add_le_add a b)

/-- **A route whose steps lose nothing gives the direct comparison.** -/
theorem exact [DecidableEq ι] (h : Sound u) (k : ι) (p : List ι) (j : ι) (w : V) (none : lost u p j w = 0) : via u k p j w = u k j w := by
  have := route h k p j w
  rw [none] at this
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm this (norm_nonneg _)))).symm

#print axioms route
#print axioms exact
end Detours

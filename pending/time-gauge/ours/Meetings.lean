import Detours

/- **Clocks that are compared only where they meet.** A route is a list of clocks, each compared with the next. This page says what the comparisons along routes fix about a comparison that was never made. It assumes that the comparisons of all pairs exist and are sound, which is the case as soon as there are hands (`Hands.exist`). -/
namespace Meetings
open scoped InnerProductSpace
open Compared Detours

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι] {u : ι → ι → V →L[ℂ] V}

/-- **Two routes differ by at most what their steps lose.** -/
theorem two_routes [DecidableEq ι] (h : Sound u) (k : ι) (p q : List ι) (j : ι) (w : V) : ‖via u k p j w - via u k q j w‖ ≤ lost u p j w + lost u q j w := by
  have a := route h k p j w
  have b := route h k q j w
  have := norm_sub_le_norm_sub_add_norm_sub (via u k p j w) (u k j w) (via u k q j w)
  rw [norm_sub_rev (via u k p j w) (u k j w)] at this
  linarith

/-- **A route that loses nothing fixes the comparison that was not made.** Let two sound sets of comparisons give the same result along one route from `j` to `k`, and let the steps of the route lose nothing of `w` in either. Then the direct comparisons of `j` with `k` do the same to `w` in both. So on a graph in which every two clocks are joined by such a route, the comparisons where clocks meet fix all comparisons. -/
theorem fixed_by_route [DecidableEq ι] {u' : ι → ι → V →L[ℂ] V} (h : Sound u) (h' : Sound u') (k : ι) (p : List ι) (j : ι) (w : V) (same : via u k p j w = via u' k p j w)
    (none : lost u p j w = 0) (none' : lost u' p j w = 0) : u k j w = u' k j w := by
  rw [← exact h k p j w none, ← exact h' k p j w none', same]

/-- **A loop that loses nothing closes.** -/
theorem loop [DecidableEq ι] (h : Sound u) (j : ι) (p : List ι) (w : V) (none : lost u p j w = 0) : via u j p j w = w := by
  rw [exact h j p j w none, h.self]
  rfl

#print axioms two_routes
#print axioms fixed_by_route
#print axioms loop
end Meetings

import Frontiers.path_capacity.extensions.ZeroTriples

namespace ClockStationary
open Real Finset
noncomputable section
namespace Dates
variable {K : Type} [Fintype K] (A : Dates K)

theorem swap {a b : ℝ} (h : A.zero (a-b)) : A.zero (b-a) :=
  (A.even _).mp ((abs_sub_comm a b) ▸ (A.even _).mpr h : A.zero |b-a|)

theorem pair {a b : ℝ} (ab : a ≠ b) (h : A.zero (a-b)) : 1 ≤ |a-b| :=
  A.spacing (abs_pos.mpr (sub_ne_zero.mpr ab)) ((A.even _).mpr h)

theorem triple {a b c r : ℝ} (ha : |a| ≤ r) (hb : |b| ≤ r) (hc : |c| ≤ r)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (u : A.zero (a-b)) (v : A.zero (c-b)) (w : A.zero (c-a)) :
    3/2 ≤ r ∨ (4/3 ≤ r ∧ 4/3 ≤ |a-b|) := by
  wlog p : a < b generalizing a b
  · rw [abs_sub_comm]
    exact this hb ha ab.symm bc ac (A.swap u) w v (lt_of_le_of_ne (le_of_not_gt p) ab.symm)
  rcases lt_or_gt_of_ne bc with h|h
  · exact (A.sorted ha hc p h (A.swap u) v w).imp_right (fun t => ⟨t.1,t.2.1⟩)
  rcases lt_or_gt_of_ne ac with k|k
  · exact (A.sorted ha hb k h w (A.swap v) (A.swap u)).imp_right (fun t => ⟨t.1,t.2.2.1⟩)
  exact (A.sorted hc hb k p (A.swap w) (A.swap u) (A.swap v)).imp_right (fun t => ⟨t.1,t.2.2.2⟩)

end Dates

end
end ClockStationary

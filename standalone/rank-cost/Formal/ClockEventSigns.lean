import Formal.ClockEventMatrix

/-!
Two types of real probe suffice. The first singles
out a change on the first dial, holding the second fixed.
The second will test balanced changes on both dials.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Event
open Readout Resonance Register Offset Universal Tolerance

variable {d : ℕ} [NeZero d]

variable {K : Type} [Fintype K] [DecidableEq K]
def point (x i : K) : ℝ := if i=x then 1 else 0
def swing (x z i : K) := point x i - point z i
variable (x z : K) (k : x ≠ z)
omit [Fintype K] in
theorem swing_range (i : K) : |swing x z i| ≤ 1 := by
  unfold swing point
  split_ifs <;> norm_num
include k in
omit [Fintype K] in
theorem swing_extremes : swing x z x = 1 ∧ swing x z z = -1 := by
  simp [swing,point,k,Ne.symm k]
theorem point_sum (u : K → ℝ) : ∑ i, point x i * u i = u x := by simp [point]
theorem swing_sum (u : K → ℝ) : ∑ i, swing x z i * u i = u x - u z := by
  simp only [swing,sub_mul,sum_sub_distrib,point_sum]
include k in
theorem swing_sq : ∑ i, (swing x z i)^2 = 2 := by
  simp only [sq,swing_sum,(swing_extremes x z k).1,(swing_extremes x z k).2]
  norm_num
def strip (y : ZMod d) (q : Choice d) := point y q.2
theorem strip_sq (y : ZMod d) : ∑ q, (strip y q)^2 = (d:ℝ) := by
  rw [Fintype.sum_prod_type]
  simp [strip,point,ZMod.card]
theorem strip_sum (y : ZMod d) (u : Choice d → ℝ) :
    ∑ q, strip y q * u q = ∑ i, u (i,y) := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => point_sum _ _

end ClockNetwork.Event

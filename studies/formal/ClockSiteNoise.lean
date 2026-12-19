import Formal.ClockSiteRead

/-!
An incoherent mixture of legal components with compatible arrows
has absolute score at most two. Copying the arrow diagram to an
unread register supplies such a mixture without changing a snapshot.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EdgeBell
open Token Circle OrderBell

variable {n q : ℕ} [NeZero n] [Fact (2 < n)]

variable (i : ZMod n) (v : Directions) (u : Wave n q)

theorem bounded (r : Bool) (k : Bool) (x : Rows n) : |diag r i v k x| ≤ 1 :=
  abs_le.mpr (by constructor <;> nlinarith [axes r i v k x,sq_nonneg (off r i v k x)])

omit [NeZero n] [Fact (2 < n)] in
theorem classical (a b c d : ℝ) (p : |a| ≤ 1) (r : |b| ≤ 1) (h : |c| ≤ 1) (k : |d| ≤ 1) :
    |Bell.chsh (a*c) (a*d) (b*c) (b*d)| ≤ 2 := by
  rw [show Bell.chsh (a*c) (a*d) (b*c) (b*d) = a*(c+d)+b*(c-d) by unfold Bell.chsh; ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  have w : |c+d| + |c-d| ≤ 2 := by
    rw [abs_le] at h k
    rw [abs_eq_max_neg,abs_eq_max_neg]
    cases le_total (c+d) (-(c+d)) <;> cases le_total (c-d) (-(c-d)) <;>
      simp only [max_def] <;> split_ifs <;> linarith
  exact (add_le_add (mul_le_of_le_one_left (abs_nonneg _) p)
    (mul_le_of_le_one_left (abs_nonneg _) r)).trans w

theorem diagonal (x : Rows n) : |row i v 0 x| ≤ 2 := by
  simp only [row,cell,zero_mul,add_zero]
  exact classical _ _ _ _ (bounded ..) (bounded ..) (bounded ..) (bounded ..)

variable [NeZero q]
theorem limited (a : OrderBell.clean u) (k : Compatible u) :
    |Bell.score (protocol i v) u| ≤ 2 * weight u := by
  rw [total i v u _ a (oriented i u a k),weight,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun z _ => ?_)
  rw [abs_mul,abs_of_nonneg (Complex.normSq_nonneg _)]
  exact mul_le_mul_of_nonneg_right (diagonal ..) (Complex.normSq_nonneg _)

theorem mixture {L : Type} [Fintype L] (f : L → Wave n q)
    (a : ∀ l, OrderBell.clean (f l)) (k : ∀ l, Compatible (f l))
    (p : ∑ l, weight (f l) = 1) :
    |∑ l, Bell.score (protocol i v) (f l)| ≤ 2 := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun l _ =>
    limited i v (f l) (a l) (k l)).trans ?_)
  rw [← mul_sum,p,mul_one]

def copied := ∑ d, Bell.score (protocol i v) (erase u d)
def noisy (b : ℝ) := b * Bell.score (protocol i v) u + (1-b) * copied i v u

theorem dephased (a : OrderBell.clean u) :
    copied i v u = ∑ z, row i v 0 z.2 * Complex.normSq (u z) := by
  have k (d) := total i v (erase u d) _ (remains u a d)
    (oriented i _ (remains u a d) (compatible u a d))
  simp only [copied,k]
  rw [sum_comm]
  simp only [← mul_sum,same_table]

theorem reduced (e : (n:ZMod q) ≠ 0) (g : Wall.energy (fixed (graph n)) u = 0) (b : ℝ) :
    noisy i v u b = ∑ z, row i v b z.2 * Complex.normSq (u z) := by
  obtain ⟨a,h⟩ := (Wall.zero _ e u).mp g
  rw [noisy,total i v u _ a (ground i u e a h),dephased i v u a,mul_sum,mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  unfold row Bell.chsh cell
  ring

end ClockNetwork.EdgeBell

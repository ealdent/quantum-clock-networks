import ClockFlow.PulseTrain
import ClockFlow.Warp

/-! A clock which is a homeomorphism, even when it compresses
the portions where the two calibrations would otherwise disagree. -/
noncomputable section
namespace ClockFlow.Golden.Waves
open Finset
variable {a x y u v h k t : ℝ} {N : ℕ} {i j m n : ℤ}

variable (g : Ratio a) (s : Scale N t)
include g s

theorem Tile.bound (q : Tile a N t x i m) :
    |train a N t x| ≤ N*t-|x-site a i m| := by
  rw [q.calc_pulse g s]
  exact margin q.2 (s.small _)

theorem Tile.control (p : Tile a N t x i m) (y : ℝ) :
    |train a N t x-train a N t y| ≤ |x-y| := by
  by_cases d : |y-site a i m| ≤ N*t
  · have u : Tile a N t y i m := ⟨p.1,d⟩
    rw [p.calc_pulse g s,u.calc_pulse g s,← sub_sub_sub_cancel_right x y (site a i m)]
    exact spatial _ _ _
  by_cases h : Active a N t y
  · obtain ⟨j,n,k⟩ := h
    have l : 2*(N*t) < |site a j n-site a i m| := by
      by_contra! z
      obtain ⟨rfl,rfl⟩ := separate g s p.1 k.1 z
      exact d k.2
    have e := (abs_sub_le (site a j n) y (site a i m)).trans
      (add_le_add le_rfl (abs_sub_le y x (site a i m)))
    rw [abs_sub_comm (site a j n) y,abs_sub_comm y x] at e
    exact (abs_sub _ _).trans (by linarith [p.bound g s,k.bound g s])
  rw [silent h,sub_zero]
  have e := abs_sub_le y x (site a i m)
  rw [abs_sub_comm y x] at e
  linarith [p.bound g s]

theorem uniform (x y : ℝ) : |train a N t x-train a N t y| ≤ |x-y| := by
  by_cases b : Active a N t x
  · obtain ⟨i,m,h⟩ := b
    exact h.control g s y
  by_cases d : Active a N t y
  · obtain ⟨i,m,h⟩ := d
    rw [abs_sub_comm,abs_sub_comm x]
    exact h.control g s x
  rw [silent b,silent d,sub_zero,abs_zero]
  exact abs_nonneg _

def clock (a : ℝ) (N : ℕ) (t x : ℝ) := x+slope N*train a N t x

theorem ordered : StrictMono (clock a N t) := by
  intro x y p
  have d : train a N t x-train a N t y ≤ y-x := by
    have e := (le_abs_self _).trans (uniform g s x y)
    rwa [abs_of_neg (sub_neg.mpr p),neg_sub] at e
  unfold clock
  linarith [mul_le_mul_of_nonneg_left d s.low,
    mul_lt_mul_of_pos_right s.thin (sub_pos.mpr p)]

theorem clock_odd (x : ℝ) : clock a N t (-x) = -clock a N t x := by
  rw [clock,clock,train_odd g s]
  ring

theorem clock_zero : clock a N t 0 = 0 := by
  have h := clock_odd g s 0
  rw [neg_zero] at h
  linarith

theorem clock_step (x : ℝ) : clock a N t (x+1) = clock a N t x+1 := by
  rw [clock,clock,repeat_train g s x]
  ring

theorem clock_rate : Calibration.Rate (clock a N t) := by
  have b : LipschitzWith 1 (train a N t) :=
    LipschitzWith.mk_one (fun x y => by rw [Real.dist_eq,Real.dist_eq]; exact uniform g s x y)
  have l : Continuous (clock a N t) :=
    continuous_id.add (continuous_const.mul b.continuous)
  refine ⟨ordered g s,l,clock_odd g s,Calibration.covers_line l (clock_odd g s) ?_⟩
  intro y
  obtain ⟨k,w⟩ := exists_nat_gt |y|
  have d (j : ℕ) : clock a N t j = j := by
    induction j with
    | zero => rw [Nat.cast_zero,clock_zero g s]
    | succ j ih => rw [Nat.cast_succ,clock_step g s,ih]
  exact ⟨k,Nat.cast_nonneg _,w.le.trans_eq (d k).symm⟩

end ClockFlow.Golden.Waves

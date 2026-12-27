import Formal.ClockInterveneFourTimes

/-! The entire joint law agrees. This is a random quarter-cycle
reading, not an independent instruction to wait a chosen duration. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open StillModel StillModel.Site StillGround Complex Finset
open scoped ComplexConjugate Real

variable {Y : Type} [Fintype Y]

def conditional (ρ : Y → Y → Kernel) (R : Sector.Table Y) : Kernel :=
  fun x y => ∑ k, ∑ l, R l k * ρ k l x y

theorem condition_born (ρ : Y → Y → Kernel) (R : Sector.Table Y) (F : Kernel) :
    jointWeight ρ R F = born (conditional ρ R) F := by
  simp only [jointWeight,conditional,born,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  calc
    _ = ∑ k, ∑ x, ∑ l, ∑ y, R l k * (ρ k l x y * F y x) :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ x, ∑ k, ∑ y, ∑ l, R l k * (ρ k l x y * F y x) := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

theorem conditional_slice (i j : Bool) (t : ℝ) (c : Hour) :
    conditional (history i j) (timeEvent (tick t) c) = dm (slice i j t c) := by
  funext x y
  simp only [conditional,history,timeEvent,dm,slice,map_sum,Finset.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun l _ => by rw [map_mul]; ring

/-- Equality of joint probabilities for every device effect. No
normalization or restriction to a subset of favorable clock readings. -/
theorem same_experiment (i j : Bool) (t : ℝ) (c : Hour) (F : Kernel) :
    jointWeight (history i j) (timeEvent (tick t) c) F =
      born (dm (timed i j (t+offset c))) F / 4 := by
  rw [condition_born,conditional_slice,read_time]
  simp only [born, dm,Pi.smul_apply,smul_eq_mul,map_mul,map_div₀,map_one,map_ofNat]
  simp only [div_eq_mul_inv,Finset.sum_mul]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem joint_hit (i j : Bool) (t : ℝ) (c : Hour) :
    (jointWeight (history i j) (timeEvent (tick t) c) (accept i j)).re =
      (1+Real.cos (t+offset c))/8 := by
  rw [same_experiment,div_eq_mul_inv,show (4:ℂ)⁻¹ = (↑((4:ℝ)⁻¹) : ℂ) by push_cast; rfl,
    mul_re,ofReal_re,ofReal_im,timed_rate]
  ring

theorem sum_clock (i j : Bool) (t : ℝ) (F : Kernel) :
    (∑ c, jointWeight (history i j) (timeEvent (tick t) c) F) =
      born (marginal i j) F := by
  simp only [jointWeight]
  rw [sum_comm]
  calc
    _ = ∑ n, ∑ m, (∑ c, timeEvent (tick t) c m n) * born (history i j n m) F := by
      refine sum_congr rfl fun n _ => ?_
      rw [sum_comm]
      simp only [Finset.sum_mul]
    _ = ∑ n, born (history i j n n) F := by simp [complete_time (tick_on_circle _),ite_mul]
    _ = _ := by
      simp only [born,marginal,Finset.sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

theorem marginal_hit (i j : Bool) (t : ℝ) :
    (∑ c, jointWeight (history i j) (timeEvent (tick t) c) (accept i j)) = 1/2 := by
  rw [sum_clock,history_chance]

end ClockNetwork.Intervene.Relay

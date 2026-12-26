import Formal.ClockWallBudget

/-!
Keep the complex phase at each single-wall blank configuration.
A comparison with any proposed spatial amplitude then separates the
cost of fitting the records from that of fitting the blank wave.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle Program Readout

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

variable {B : Type} [Fintype B] (F : Board (graph n) B) (h : Program.Field (ZMod n))

omit [NeZero q] in
theorem blank_fit (v : Program.Wave (graph n) B) (w : ZMod n → ℂ) :
    (∑ p, weight (fun i => top (v p) i - init h p * w i)) ≤
      fieldCost h v + weight (fun i => component h v i - w i) := by
  have k := sum_le_sum (s:=univ) fun i _ => projected_cost h (column v i) (w i)
  rw [sum_add_distrib] at k
  simp only [weight,mul_comm (init h _) (w _)]
  rw [sum_comm]
  exact k.trans (add_le_add_right (blank_cost h v) _)

omit [NeZero q] in
theorem single_fit (v : Program.Wave (graph n) B) (w : ZMod n → ℂ)
    {s : ℝ} (qs : 1 ≤ s) :
    Program.norm (fun p a => v p a - profile F h w p a) ≤
      branchFactor n s * (perColor F h v + weight (fun i => component h v i - w i) / s) := by
  have z := sum_le_sum (s:=univ) fun p _ =>
    to_origins (run F p) (v p) (fun i => init h p * w i) qs
  rw [← mul_sum,sum_add_distrib,← sum_div] at z
  refine z.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (branch_ge n qs)))
  rw [perColor,add_assoc]
  refine add_le_add le_rfl ((div_le_div_of_nonneg_right (blank_fit h v w)
    (zero_le_one.trans qs)).trans ?_)
  rw [add_div]
  exact add_le_add (div_le_self (cost_nn ..) qs) le_rfl

variable (e : (n:ZMod q) ≠ 0) (u : Wave n q B)

def history (w : Index n q → ℂ) : Wave n q B :=
  assemble (fun c => profile F h (fun t => w (t,c)))

def sqDistance (u v : Wave n q B) := mass (fun p z => u p z - v p z)

include e

theorem sheet_distance (v : ZMod q → Program.Wave (graph n) B) :
    sqDistance u (assemble v) = omitted u + ∑ c, Program.norm (fun p a => sheet u c p a - v c p a) := by
  simp only [sqDistance,mass,omitted,Program.norm]
  conv_rhs => lhs; rhs; rw [sum_comm]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  have g (z) : (if Single z.1 then 0 else Complex.normSq (u p z - assemble v p z)) =
      (if Single z.1 then 0 else Complex.normSq (u p z)) := by
    by_cases a : Single z.1 <;> simp [assemble,a]
  rw [weight,sum_fibers e,reduced_mass e,sum_strips]
  simp only [weight,g,assembled e,sheet,strip]
  conv_lhs => lhs; rw [sum_comm]
  ring

theorem fit (w : Index n q → ℂ) {s : ℝ} (qs : 1 ≤ s)
    (err : weight (fun r => beta h u r - w r) ≤ s * kinetic (beta h u)) :
    sqDistance u (history F h w) ≤ branchFactor n s * joint F h u := by
  have z := sum_le_sum (s:=univ) fun c _ =>
    single_fit F h (sheet u c) (fun t => w (t,c)) qs
  rw [← mul_sum,sum_add_distrib,← sum_div] at z
  have d : (∑ c, weight (fun i => component h (sheet u c) i - w (i,c))) / s ≤
      kinetic (beta h u) := by
    rw [div_le_iff₀ (zero_lt_one.trans_le qs),mul_comm]
    rw [weight,Fintype.sum_prod_type,sum_comm] at err
    exact err
  have m := branch_ge n qs
  rw [history,sheet_distance e]
  refine le_trans (add_le_add (le_mul_of_one_le_left (omitted_nn e u) m) z) ?_
  rw [← mul_add, ← add_assoc]
  exact mul_le_mul_of_nonneg_left ((add_le_add le_rfl d).trans (joint_lower F h e u))
    (zero_le_one.trans m)

end ClockNetwork.Wall

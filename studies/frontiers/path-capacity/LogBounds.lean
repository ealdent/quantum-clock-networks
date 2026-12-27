import Frontiers.path_capacity.extensions.Logarithm

/-! One-sided logarithm bounds at rational endpoints. Each finite
sum and its tail are evaluated by Lean's proof-producing normalizer. -/
namespace PathCode
open Real Finset
noncomputable section

set_option maxHeartbeats 2200000

theorem log_a : log 0.313789130723958 ≤ -1.15903407687405 := by
  apply bound_up 2 26 (by norm_num) (by norm_num)
  norm_num [tail,poly,Finset.sum_range_succ]

theorem log_b : log 0.012528268615544 ≤ -4.37976769874834 := by
  apply bound_up 6 21 (by norm_num) (by norm_num)
  norm_num [tail,poly,Finset.sum_range_succ]

theorem log_c : log 0.673682600660500 ≤ -0.39499619788829 := by
  apply bound_up 0 31 (by norm_num) (by norm_num)
  norm_num [tail,poly,Finset.sum_range_succ]

theorem log_d : -0.83247912650326 ≤ log 0.434969603866768 := by
  apply bound_down 1 18 (by norm_num) (by norm_num)
  norm_num [tail,poly,Finset.sum_range_succ]

theorem log_e : -0.57087575081689 ≤ log 0.565030396133231 := by
  apply bound_down 1 18 (by norm_num) (by norm_num)
  norm_num [tail,poly,Finset.sum_range_succ]

end
end PathCode

import Frontiers.path_capacity.extensions.DialSpectrum
import Frontiers.path_capacity.extensions.Values

/-! Both sides of the information interval. Use exact rational
bounds on the remainder for each of the three logarithms. -/
namespace PathClock.Dial
open Real
noncomputable section

def score := negMulLog odd + negMulLog small + negMulLog large

set_option maxHeartbeats 1800000

theorem log_odd :
    log 0.3485048856 ≤ -1.0541030 ∧ -1.0541031 ≤ log 0.3485048855 := by
  constructor
  · apply PathCode.bound_up 1 19 (by norm_num) (by norm_num)
    norm_num [PathCode.tail,PathCode.poly,Finset.sum_range_succ]
  · apply PathCode.bound_down 1 19 (by norm_num) (by norm_num)
    norm_num [PathCode.tail,PathCode.poly,Finset.sum_range_succ]

theorem log_small :
    log 0.008851010 ≤ -4.7272237 ∧ -4.7272240 ≤ log 0.008851008 := by
  constructor
  · apply PathCode.bound_up 7 13 (by norm_num) (by norm_num)
    norm_num [PathCode.tail,PathCode.poly,Finset.sum_range_succ]
  · apply PathCode.bound_down 7 13 (by norm_num) (by norm_num)
    norm_num [PathCode.tail,PathCode.poly,Finset.sum_range_succ]

theorem log_large :
    log 0.642644106 ≤ -0.4421641 ∧ -0.4421642 ≤ log 0.642644105 := by
  constructor
  · apply PathCode.bound_up 0 25 (by norm_num) (by norm_num)
    norm_num [PathCode.tail,PathCode.poly,Finset.sum_range_succ]
  · apply PathCode.bound_down 0 25 (by norm_num) (by norm_num)
    norm_num [PathCode.tail,PathCode.poly,Finset.sum_range_succ]

theorem bits : 1.0002996 * log 2 < score ∧ score < 1.0002999 * log 2 := by
  unfold score
  constructor
  · linarith [PathCode.under odd_box (by norm_num) (by norm_num) log_odd.1,
      PathCode.under small_box (by norm_num) (by norm_num) log_small.1,
      PathCode.under large_box (by norm_num) (by norm_num) log_large.1,PathCode.two_log.2]
  linarith [PathCode.over odd_box (by norm_num) (by norm_num) log_odd.2,
    PathCode.over small_box (by norm_num) (by norm_num) log_small.2,
    PathCode.over large_box (by norm_num) (by norm_num) log_large.2,PathCode.two_log.1]

end
end PathClock.Dial

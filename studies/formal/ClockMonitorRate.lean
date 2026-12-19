import Formal.ClockMonitorContrast

/-!
Choose the largest honest fraction allowed by the
contrast bound. This one setting works for every event.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Monitor
open Readout Resonance Register Offset Universal

variable {d : ℕ} [NeZero d]

variable (d2 : 2 ≤ d) (b : ℝ) (z : 0 ≤ b) (see : Bool)
def factor (d : ℕ) := if see then room d else 1
def rate (d : ℕ) := min 1 (b / factor see d)
include d2
theorem factor_pos : 0 < factor see d := by
  cases see
  · exact one_pos
  exact room_pos d2

include z in
theorem share : 0 ≤ rate b see d ∧ rate b see d ≤ 1 ∧
    rate b see d * (if see then room d else 1) ≤ b := by
  have x := factor_pos d2 see
  exact ⟨le_min zero_le_one (div_nonneg z x.le),min_le_left _ _,
    (le_div_iff₀ x).mp (min_le_right _ _)⟩

theorem good_rate :
    rate b see d * room d = min (room d) (if see then b else room d*b) := by
  rw [rate,min_mul_of_nonneg _ _ (room_pos d2).le,one_mul]
  cases see
  · simp [factor,mul_comm]
  simp [factor,(room_pos d2).ne']

include z in
theorem optimal_coin : feasible (coin (d:=d) see (rate b see d)) b see := by
  obtain ⟨p,q,k⟩ := share d2 b z see
  exact coin_feasible see _ p q b k

end ClockNetwork.Monitor

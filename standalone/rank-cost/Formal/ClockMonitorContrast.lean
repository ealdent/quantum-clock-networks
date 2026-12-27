import Formal.ClockMonitorCoin

/-!
With the flag the farthest a point distribution can
be from uniform is one minus the uniform point mass.
Without the flag two distinct points can be disjoint.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Monitor
open Readout Resonance Register Offset Universal

variable {d : ℕ} [NeZero d]

variable (see : Bool) (t : ℝ) (u : 0 ≤ t) (v : t ≤ 1)
variable (b : ℝ) (S : Finset (ZMod d))
theorem room_pos (d2 : 2 ≤ d) : 0 < room d :=
  sub_pos.mpr ((div_lt_one Event.pos_d).mpr (by exact_mod_cast (show 1 < d by omega)))

theorem centered (j : ZMod d) :
    |Event.tick S j - Event.fraction d S.card| ≤ room d := by
  have g : S.card ≤ d := by simpa [ZMod.card] using card_le_univ S
  obtain ⟨a,c⟩ := Event.interval g
  rw [Event.tick,room]
  by_cases h : j ∈ S
  · rw [if_pos h,abs_of_nonneg (sub_nonneg.mpr c)]
    exact sub_le_sub_left (div_le_div_of_nonneg_right
      (by exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨j,h⟩) : (1:ℝ) ≤ S.card)
      Event.pos_d.le) _
  rw [if_neg h,zero_sub,abs_neg,abs_of_nonneg a,Event.fraction]
  have v : S.card + 1 ≤ d := by
    simpa [card_insert_of_notMem h,ZMod.card] using card_le_univ (insert j S)
  rw [le_sub_iff_add_le,← add_div,div_le_one Event.pos_d]
  exact_mod_cast v

omit [NeZero d] in
theorem apart (i j : ZMod d) : |Event.tick S j - Event.tick S i| ≤ 1 := by
  rcases Event.tick_bit S j with a|a <;> rcases Event.tick_bit S i with w|w <;>
    norm_num [a,w]

include u in
theorem priced_coin (h : t * (if see then room d else 1) ≤ b) :
    close (mix (coin see t) S) b := by
  intro i j
  rw [coin_event,coin_event]
  apply le_trans _ h
  cases see
  · simp only [portion,Bool.false_eq_true,false_and,if_false,add_sub_add_right_eq_sub,
      ← mul_sub,abs_mul,abs_of_nonneg u]
    exact mul_le_mul_of_nonneg_left (apart S i j) u
  have e : portion true t true * Event.tick S j + (1-portion true t true)*Event.fraction d S.card -
        (portion true t false * Event.tick S i + (1-portion true t false)*Event.fraction d S.card) =
      t * (Event.tick S j - Event.fraction d S.card) := by
    simp [portion]
    ring
  rw [e,abs_mul,abs_of_nonneg u]
  exact mul_le_mul_of_nonneg_left (centered S j) u

include u v in
theorem coin_feasible (h : t * (if see then room d else 1) ≤ b) :
    feasible (coin (d:=d) see t) b see :=
  ⟨valid_coin see t u v,coin_normal see t,legal_coin see t,fun S => priced_coin see t u b S h⟩

end ClockNetwork.Monitor

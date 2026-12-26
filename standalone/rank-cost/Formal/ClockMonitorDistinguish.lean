import Formal.ClockMonitorMidway

/-!
The binary optimum doubles its initial slope when
the completion bit is available. It can never exceed
one fifth on unconditioned clock histories.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Monitor
open Readout Resonance Register Offset Universal

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Apparatus
variable (L : Model d X Y) (G : Operator (X × X)) (free : L.free = Witness.joined G 0)
variable (r : Y → ℂ) (h : weight r = 1) (b : ℝ) (z : 0 ≤ b) (see : Bool)
variable (p q : Choice d) (w : Event.lag p ≠ Event.lag q)
include free z in
theorem midway_ok (i : ZMod d) : binary L (meter (midway b see i) Y) b see := by
  refine ⟨meter_effect _ (midway_iv b z see i),?_,fun α β _ _ => ?_⟩
  · cases see
    · right
      simp [meter,midway]
    exact Or.inl rfl
  exact sufficient _ b (midway_close b z see i) L G free α β

include free h z w in
theorem distinguish :
    IsGreatest {x | ∃ M, binary L M b see ∧ contrast L M r p q = x} (width b see / 5) := by
  refine ⟨⟨_,midway_ok L G free b z see (Event.lag p),?_⟩,?_⟩
  · rw [difference,read_table r h,midway_distance b z see _ _ w]
  rintro _ ⟨M,k,rfl⟩
  exact max_contrast L M r h b z see p q k

theorem tenth_binary : width 0.1 false / 5 = 1/50 ∧ width 0.1 true / 5 = 1/25 := by
  norm_num [width]

theorem last_word : width b see / 5 = 1/5 ↔ (if see then 1/2 else 1) ≤ b := by
  rw [div_left_inj' (by norm_num : (5:ℝ) ≠ 0),width,min_eq_left_iff]
  cases see <;> simp
  constructor <;> intro h <;> linarith

end ClockNetwork.Monitor

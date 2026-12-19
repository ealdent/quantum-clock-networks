import Formal.ClockEventUnion

/-!
A near-perfect pair game must nearly resolve the
balanced question as well. Quantify the loss without
assuming which incorrect labels are most likely.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Event
open Readout Resonance Register Offset Universal Tolerance

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (d2 : 2 ≤ d) (L : Model d X Y) (r : Y → ℂ) (h : weight r = 1)
variable (M : Choice d → Operator (Space d X × Y)) (ε : ℝ) (b : 0 ≤ ε)
variable (m : grouped L M ε) (S : Finset (Choice d))
local notation "β" => fraction d (d/2)

theorem small_side : β ≤ 1/2 := by
  rw [fraction,div_le_div_iff₀ pos_d (by norm_num),one_mul]
  exact_mod_cast (show d/2*2 ≤ d by omega)

omit [NeZero d] in
theorem flag_bit : bit (flag S) := fun _ => by rw [flag];split <;> simp

include h m in
theorem missed (q : Choice d) :
    centered (flag S) β q * (flag S q - answer L r M S q) ≤
      (1-β)*(1-prob L r M q q) := by
  have p := interval (Nat.div_le_self d 2)
  by_cases e : q ∈ S
  · rw [centered,show flag S q = 1 from if_pos e]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (yes_rate L r h M ε m.2 q S q e) _) (sub_nonneg.mpr p.2)
  have w := no_rate L r h M ε m.2 q S q e
  have z : 0 ≤ answer L r M S q := (m.2 S).1.lower _
  rw [centered,show flag S q = 0 from if_neg e,zero_sub,zero_sub,neg_mul_neg]
  exact mul_le_mul (by linarith [small_side (d:=d)]) w z (sub_nonneg.mpr p.2)

include h m d2 in
theorem accuracy (k : regular (flag S) β) :
    success L r M ≤ 1-β*(1-separation (flag S) (answer L r M S)) := by
  have w := sum_le_sum (s:=univ) (fun q _ => missed L r h M ε m S q)
  simp only [mul_sub,sum_sub_distrib,centered_value _ _ k (flag_bit S),mul_one,
    sum_const,card_univ,nsmul_eq_mul,all_real,← mul_sum] at w
  have v := pos_d (d:=d)
  have t := peak_pos d2
  have z : 0 < 1-β := by linarith [small_side (d:=d)]
  have e : 0 < β := by unfold peak spread at t; exact pos_of_mul_pos_left t z.le
  rw [success,separation,peak,spread]
  unfold spread at w
  field_simp
  nlinarith only [w]

end ClockNetwork.Event

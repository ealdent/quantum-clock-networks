import Formal.ClockWitnessAllTrials

/-!
Give all three detectors a vote. On a pair of sharp branches
only equal times can score. With even one random report,
agreement with a memory guess costs a factor 1/d.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (Q : Meter d Y) (i j : Slot d X) (v : Y → ℂ)
def vote (i j : Slot d X) (v : Y → ℂ) :=
  ∑ t, report t i * report t j * (Q.effect t v v).re

omit [Fintype X] [NeZero d] in
theorem report_nn (t : ZMod d) : 0 ≤ report t i := by
  cases i with
  | inl i => simp [report];split <;> simp
  | inr x => simp [report]

omit [Fintype X] in
theorem vote_nn : 0 ≤ vote Q i j v :=
  sum_nonneg fun t _ => mul_nonneg (mul_nonneg (report_nn i t) (report_nn j t))
    (Q.nonneg ..)

omit [Fintype X] in
theorem vote_sharp (a b : ZMod d) :
    vote Q (X:=X) (.inl a) (.inl b) v = if a=b then (Q.effect a v v).re else 0 := by
  rw [vote,sum_eq_single a]
  · simp [report,eq_comm (a:=b)]
  · exact fun i _ h => by simp [report,Ne.symm h]
  simp

omit [Fintype X] in
theorem vote_comm : vote Q i j v = vote Q j i v :=
  sum_congr rfl fun t _ => by rw [mul_comm (report t i)]

omit [Fintype X] in
theorem vote_out (x : X) :
    vote Q (.inr x) j v ≤ weight v / d := by
  have h (t : ZMod d) : report t j ≤ 1 := by
    cases j with
    | inl a => simp [report];split <;> simp
    | inr b =>
      exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)) |>.trans (by simp)
  calc
    _ ≤ ∑ t, (1/(d:ℝ)) * (Q.effect t v v).re := by
      exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (report_nn (.inr x) t) (h t)) (Q.nonneg ..)
    _ = _ := by rw [← mul_sum,← Complex.re_sum,Q.total,dot_self,Complex.ofReal_re,
      one_div,inv_mul_eq_div]

end ClockNetwork.Witness

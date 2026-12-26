import Formal.ClockEventLagAll

/-!
Evaluate the two thresholds in rounds with an even
or odd number of labels and obtain short formulas for
the six-tick example.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Event
open Readout Resonance Register Offset Universal Tolerance

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (d2 : 2 ≤ d) (L : Model d X Y) (r : Y → ℂ) (h : weight r = 1)
variable (M : ZMod d → Operator (Space d X × Y)) (ε : ℝ) (b : 0 ≤ ε)

theorem odd_sq (o : Odd d) : charge L ^ 2 = L.a^2 * (1 - 1/(d:ℝ)^2) := by
  have j : (↑(d/2:ℕ):ℝ)*2+1=d := by
    exact_mod_cast (show d/2*2+1=d by obtain ⟨x,hx⟩ := o;omega)
  rw [charge_sq,peak,spread,fraction]
  congr 1
  have w := pos_d (d:=d)
  field_simp
  nlinarith only [j,congrArg (fun x => x^2) j]

theorem per_answer_charge :
    fee L (fraction d 1) = 2 * |L.a| * Real.sqrt ((d:ℝ)-1)/d := by
  have p := pos_d (d:=d)
  have s : 0 ≤ (d:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ d from NeZero.one_le))
  rw [fee,spread,fraction,Nat.cast_one,show 1/(d:ℝ)*(1-1/d) =
    (d-1)/d^2 by field_simp,Real.sqrt_div s,Real.sqrt_sq p.le,mul_div_assoc]

variable (C : Model 6 X Y) (a : C.a = 1)
include a
theorem six_fee : charge C = 1 := by
  rw [even C (by exact ⟨3,rfl⟩),a,abs_one]
theorem six_one : fee C (fraction 6 1) = Real.sqrt 5 / 3 := by
  rw [per_answer_charge,a,abs_one]
  norm_num
  ring
theorem six_quarter : top C 0.1 (6/2) = 1/4 := by
  change (1+((6:ℝ)-1)*min 1 (0.1 / charge C))/6 = _
  rw [six_fee C a]
  norm_num
theorem six_single : top C 0.1 1 = 1/6 + Real.sqrt 5/20 := by
  unfold top rate
  rw [six_one C a,min_eq_right (by
    rw [div_le_iff₀ (by positivity),one_mul,le_div_iff₀ (by positivity)]
    exact Real.le_sqrt_of_sq_le (by norm_num))]
  norm_num
  field_simp
  nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

end ClockNetwork.Event

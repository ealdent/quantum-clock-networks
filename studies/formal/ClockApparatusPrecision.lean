import Formal.ClockApparatusCost

/-!
Certify decimal lower bounds for the required standard
deviation at unit coupling, full visibility, a known second
dial and an absolute shortfall of at most 0.0001.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y]

open Flag

theorem guessing_coefficient : charge 1 1 6 1 = (5+Real.sqrt 7)/882 := by
  norm_num [charge,meanLength,tilt,length0,div_pow,show (Real.sqrt 7)^4 = 49 by
    rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt (by norm_num)];norm_num]
  ring

theorem change_coefficient : eventCharge 1 1 1 = 2*Real.sqrt 3/45 := by
  norm_num [eventCharge,Flag.factor,div_pow,show (Real.sqrt 3)^4 = 9 by
    rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt (by norm_num)];norm_num]
  ring

variable (r : Reference Y) (p : Offset.Top)
theorem centered_bound : width r p 1 ≤ (5.917285993093534/2)^2 + r.variance := by
  rw [width,one_mul]
  have k : 0 < p.level := by linarith [p.low]
  gcongr
  linarith [p.high]

theorem guess_precision (g : charge 1 1 6 1 ≤ 0.0001 * width r p 1) :
    8.82796 ≤ Real.sqrt r.variance := by
  rw [guessing_coefficient] at g
  have h : 2.64575131 ≤ Real.sqrt 7 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [Real.le_sqrt (by norm_num) r.nonnegative]
  linarith only [g,h,centered_bound r p]

theorem event_precision (g : eventCharge 1 1 1 ≤ 0.0001 * width r p 1) :
    27.58707 ≤ Real.sqrt r.variance := by
  rw [change_coefficient] at g
  have h : 1.7320508 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [Real.le_sqrt (by norm_num) r.nonnegative]
  linarith only [g,h,centered_bound r p]

end ClockNetwork.Apparatus

import Formal.ClockLampPathClosure

/-!
At two ordered cutoffs the total change, including the start
and the end at zero, gives a sharp tradeoff. In particular,
switching the sign from positive to negative costs the sum
of their magnitudes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampPath
open Readout Resonance Register Offset Apparatus Grouped

open LampProfile LampCut LampOrbit LampLimit FiniteDial Spectrum Storage
variable {n : ℕ} {A : Type} [Fintype A] {a d z : ℝ}

theorem two (y : Fin 2 → ℝ) :
    amount (step y) = (|y 0| + |y 1-y 0| + |y 1|)/2 := by
  have a : step y 0 = y 0 := by
    rw [step,show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,Fin.snoc_castSucc]
    simp
  have b : step y 1 = y 1 - y 0 := by
    rw [step,show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,Fin.snoc_castSucc,
      show (1 : Fin 2).castSucc = (0 : Fin 2).succ from rfl,Fin.cons_succ]
  have c : step y 2 = -y 1 := by
    rw [step,show (2 : Fin 3) = Fin.last 2 from rfl,Fin.snoc_last,
      show Fin.last 2 = (1 : Fin 2).succ from rfl,Fin.cons_succ,zero_sub]
  rw [amount,Fin.sum_univ_three,a,b,c,abs_neg]

theorem reversal {x y : ℝ} (h : 0 ≤ x) (k : 0 ≤ y) :
    amount (step ![x,-y]) = x+y := by
  rw [two]
  change (|x| + |-y-x| + |-y|)/2 = _
  rw [abs_of_nonneg h,abs_of_nonpos (by linarith : -y-x ≤ 0),abs_neg,abs_of_nonneg k]
  ring

theorem jump (y : Fin 2 → ℝ) : |y 0-y 1| ≤ amount (step y) := by
  rw [two,abs_sub_comm (y 1)]
  linarith only [abs_sub (y 0) (y 1)]

theorem sorted {x y : ℝ} (h : x ≤ y) : Monotone ![x,y] := by
  intro i j t
  fin_cases i <;> fin_cases j <;> simp_all

end ClockNetwork.LampPath

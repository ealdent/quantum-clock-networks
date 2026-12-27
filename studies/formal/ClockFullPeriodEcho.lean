import Formal.ClockFullPeriodClock

/-!
The normalized return sequence has just three potentially nonzero positions in each period. In particular the closing edge is the conjugate of the first.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FullPeriod
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {f g : ℕ → X → ℂ} {U : Mat X} {v : X → ℂ}
variable {d n i j l m : ℕ} {z : ℂ}
variable {k : Fin (d+1)}

def echo (k : Fin (d+1)) (z : ℂ) := SignWindow.lag (orbit k z)
def radius (k : Fin (d+1)) (z : ℂ) := ((d+1:ℕ):ℝ) / mass k z

theorem ratio (h : Minimum k z) (w : 0 < mass k z) (j : ℕ) :
    echo k z j = moment k z j / (mass k z : ℂ) := by
  rw [echo,SignWindow.lag,dot,omit_zero,sum_div]
  apply sum_congr rfl
  intro i _
  rw [output,output,pow_zero,one_mul,mul_left_comm,squared h w]
  ring

theorem ready (h : Minimum k z) (w : 0 < mass k z) : dot (start k z) (start k z) = 1 := by
  have e := ratio h w 0
  rw [echo,SignWindow.lag,orbit,SignWindow.zero] at e
  rw [e,moment]
  simp only [pow_zero,mul_one,← Complex.ofReal_sum]
  exact div_self (Complex.ofReal_ne_zero.mpr w.ne')

theorem source (h : Minimum k z) (w : 0 < mass k z) :
    Orbit (orbit k z) := SignWindow.clock (valid k) (ready h w)

theorem head (h : Minimum k z) (w : 0 < mass k z) (p : 2 ≤ d) :
    echo k z 1 = z * (radius k z : ℂ) := by
  rw [ratio h w,first _ _ p,radius,Complex.ofReal_div,Complex.ofReal_natCast,mul_div_assoc]

theorem interior (h : Minimum k z) (w : 0 < mass k z) (a : 1 < i) (b : i < d) :
    echo k z i = 0 := by
  rw [ratio h w,moments _ _ (by omega) b.le,if_neg a.ne,if_neg b.ne,mul_zero,
    mul_zero,add_zero,zero_div]

theorem last (h : Minimum k z) (w : 0 < mass k z) (p : 2 ≤ d) :
    echo k z d = conj (echo k z 1) := by
  rw [head h w p,ratio h w,moments _ _ (by omega) le_rfl,if_neg (by omega),
    if_pos rfl,mul_zero,zero_add,map_mul,Complex.conj_ofReal,radius,
    Complex.ofReal_div,Complex.ofReal_natCast,mul_div_assoc]

end ClockNetwork.FullPeriod

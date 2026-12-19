import Formal.ClockFlagGame

/-!
Two different offsets also define a binary discrimination
experiment. Mix their coherent packets with real weights.
Interchanging the weights cancels the cross terms.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Flag
open Readout Resonance Register Offset

variable {d : ℕ} [NeZero d]

open scoped ComplexConjugate

variable (η : ℝ) (i j : ZMod d)
def combine (a b : ℝ) (z : Window d) :=
  (a:ℂ)*tag η i z + (b:ℂ)*tag η j z

theorem inner_linear (v : Window d → ℂ) (a b : ℝ) :
    dot (combine η i j a b) v = (a:ℂ)*dot (tag η i) v + (b:ℂ)*dot (tag η j) v := by
  unfold combine
  rw [← dual,linear_dot,map_add,map_mul,map_mul,Complex.conj_ofReal,
    Complex.conj_ofReal,dual,dual]

theorem inner_packets (h : i ≠ j) (a b u v : ℝ) :
    dot (combine η i j a b) (combine η i j u v) =
      ((a*u+b*v+(a+b)*(u+v)*η^2:ℝ):ℂ) := by
  rw [inner_linear]
  unfold combine
  rw [linear_dot,linear_dot]
  simp only [tag_dot,if_neg h,if_neg (Ne.symm h)]
  push_cast
  ring

variable {r : ℕ} [NeZero r]
theorem difference (Q : Meter r (Window d)) (k : ZMod r) (a b : ℝ) :
    expect Q k (combine η i j a b) - expect Q k (combine η i j b a) =
      (a^2-b^2)*(expect Q k (tag η i)-expect Q k (tag η j)) := by
  unfold expect combine
  simp only [Q.left,Q.linear,Complex.conj_ofReal,Complex.add_re,Complex.re_ofReal_mul]
  ring

end ClockNetwork.Flag

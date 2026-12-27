import Formal.ClockOffsetUnitBudget
import Formal.ClockOffsetDetectability

/-!
A local observer has the comparison flag and its pointer,
with no access to the two dials, the banks or earlier flags.
The unused nonzero labels of the idle pointer remain present.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Flag
open Readout Resonance Register Offset

variable {d : ℕ} [NeZero d]

open scoped ComplexConjugate

abbrev Window (d : ℕ) := Bool × ZMod d
def packet (a : ℂ) (v : Source d) (p : Window d) :=
  if p.1 then v p.2 else a*Meter.ket 0 p.2
def idle (d : ℕ) [NeZero d] := packet 1 (0 : Source d)
def label (i : ZMod d) := packet 0 (Meter.ket i)
def tag (η : ℝ) (i : ZMod d) := packet η (Meter.ket i)

theorem packet_dot (a b : ℂ) (v w : Source d) :
    dot (packet a v) (packet b w) = conj a*b + dot v w := by
  simp [dot,Window,Fintype.sum_prod_type,packet,Meter.ket,
    add_comm]

theorem basis_dot (i : ZMod d) (v : Source d) : dot (Meter.ket i) v = v i := by
  simp [dot,Meter.ket]

theorem idle_unit (d : ℕ) [NeZero d] : weight (idle d) = 1 := by
  apply Complex.ofReal_injective
  rw [← dot_self,idle,packet_dot]
  simp [dot]

theorem as_sum (η : ℝ) (i : ZMod d) :
    tag η i = (η:ℂ) • idle d + label i := by
  funext p
  cases p with
  | mk c j => cases c <;> simp [idle,packet,tag,label]

theorem tag_dot (η : ℝ) (i j : ZMod d) :
    dot (tag η i) (tag η j) =
      ((η^2:ℝ):ℂ) + if i = j then 1 else 0 := by
  simp only [tag,packet_dot,basis_dot,Meter.ket,Complex.ofReal_mul,Complex.conj_ofReal,pow_two,
    eq_comm]

end ClockNetwork.Flag

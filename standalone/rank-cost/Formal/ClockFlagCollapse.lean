import Formal.ClockFlagGain

/-!
A sharp measurement of the last flag, retaining both
outcomes, is exactly the zero-visibility experiment. The
subsequent detector may depend on the flag block.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Flag
open Readout Resonance Register Offset

variable {d : ℕ} [NeZero d]

def block (b : Bool) (w : Window d → ℂ) (z : Window d) :=
  if z.1=b then w z else 0

variable {r : ℕ} [NeZero r] (Q : Meter r (Window d)) (k : ZMod r)
def afterFlag (w : Window d → ℂ) :=
  expect Q k (block true w) + expect Q k (block false w)

theorem collapsed : afterFlag Q k = noisy Q k 0 := by
  funext w
  let u := block true w
  let v := block false w
  have sum : Q.effect k w w =
      Q.effect k u u + Q.effect k u v + Q.effect k v u + Q.effect k v v := by
    have eq : w = fun z => 1*u z+1*v z := by
      funext z;cases h : z.1 <;> simp [u,v,block,h]
    rw [eq,Q.left,Q.linear,Q.linear,map_one]
    ring
  have diff : Q.effect k (sign (-1) w) (sign (-1) w) =
      Q.effect k u u - Q.effect k u v - Q.effect k v u + Q.effect k v v := by
    have eq : sign (-1) w = fun z => 1*u z+(-1)*v z := by
      funext z;cases h : z.1 <;> simp [u,v,block,sign,h]
    rw [eq,Q.left,Q.linear,Q.linear,map_one,map_neg,map_one]
    ring
  simp only [afterFlag,noisy,expect,sum,diff,Complex.add_re,Complex.sub_re]
  unfold u v
  ring

theorem basis (i : ZMod d) :
    (axes d 0).vec i = label i := by
  funext z
  simp [axes,rotated,tilt,cut,length0,label,sharp,constant,packet]

theorem guesses_on_idle (k : ZMod d) : expect (reader d 0) k (idle d) = 1/d := by
  let F := axes d 0
  have e (i : ZMod d) : dot (F.vec i) (idle d) = 0 := by
    rw [show F.vec i = label i from basis i,idle,label,packet_dot]
    simp [dot]
  have zero : F.coefficients (idle d) = 0 := funext e
  change (F.element k (idle d) (idle d)).re = _
  rw [Family.element,e,mul_zero,zero,dot_self,idle_unit]
  simp [dot]

end ClockNetwork.Flag

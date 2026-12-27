import Formal.ClockOddPowerCalendar

/-!
Three strictly increasing offsets have a nonzero factor at every odd order above one. The return gap has the opposite orientation.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddPower
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ToneRead (spin)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {p q f g : X → ℝ} {s : Finset ℝ} {m n k : ℕ} {u v a t : ℝ}
open Filter Topology
open UnitaryClock (Model drive)
variable {U : Mat X} {C : Model U} {x : X → ℂ} {d : I → ℝ}
open OddLag (center mean moment wave First Centered Balanced)
open Asymptotics
variable {A B : ℝ → ℂ} {b : ℝ}

def three (u v : ℝ) : Fin 3 → ℝ := ![0,u,u+v]
def turn : Equiv.Perm (Fin 3) := (finRotate 3).symm
def triangle (p f : X → ℝ) (u v t : ℝ) :=
  OddLag.wave p f (u*t) * OddLag.wave p f (v*t) * conj (OddLag.wave p f ((u+v)*t))

theorem triple (C : Model U) (x : X → ℂ) (u v t : ℝ) :
    cycle C x (three u v) turn t = triangle (OddLag.weight C x) C.F u v t := by
  simp only [cycle,loopValue,Fin.prod_univ_three,OddLag.dates,dates,show turn 0=2 by decide,
    show turn 1=0 by decide,show turn 2=1 by decide,show three u v 0 = 0 by rfl,
    show three u v 1 = u by rfl,show three u v 2 = u+v by rfl,zero_mul,zero_sub,OddLag.negative,sub_zero]
  rw [add_mul,add_sub_cancel_left,triangle,add_mul]
  ring

theorem gaps (k : ℕ) (u v : ℝ) :
    factor (2*k+1) (three u v) turn = u^(2*k+1)+v^(2*k+1)-(u+v)^(2*k+1) := by
  simp only [factor,Fin.sum_univ_three,show turn 0=2 by decide,show turn 1=0 by decide,
    show turn 2=1 by decide,show three u v 0 = 0 by rfl,
    show three u v 1 = u by rfl,show three u v 2 = u+v by rfl,
    zero_sub,sub_zero,add_sub_cancel_left,pow_succ _ (2*k),pow_mul,neg_sq]
  ring

theorem strict (b : 1 ≤ k) (r : 0 < u) (s : 0 < v) :
    u^(2*k+1)+v^(2*k+1) < (u+v)^(2*k+1) := by
  have a := pow_lt_pow_left₀ (lt_add_of_pos_right u s) r.le (show 2*k ≠ 0 by omega)
  have c := pow_lt_pow_left₀ (lt_add_of_pos_left v r) s.le (show 2*k ≠ 0 by omega)
  rw [pow_succ,pow_succ,pow_succ,mul_add]
  exact add_lt_add (mul_lt_mul_of_pos_right a r) (mul_lt_mul_of_pos_right c s)

theorem triangle_limit (e : dot x x = 1)
    (h : First (OddLag.weight C x) (center (OddLag.weight C x) C.F) k) (u v : ℝ) :
    Signal (2*k+1) (triangle (OddLag.weight C x) C.F u v)
      (scale (OddLag.weight C x) (center (OddLag.weight C x) C.F) k *
        (u^(2*k+1)+v^(2*k+1)-(u+v)^(2*k+1))) := by
  rw [← gaps,← funext (triple C x u v)]
  exact response e h _ _

end ClockNetwork.OddPower

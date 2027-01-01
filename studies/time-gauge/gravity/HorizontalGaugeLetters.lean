import HorizontalGaugeRates

/-! # Bounded local labels for the observed polynomial algebra -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic
namespace Bounded
open Quantum Quantum.Forced TorusSpace Wheeler Quantum.HJ
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 2048


def denom (t : ℝ) (ht : 0 < t) (a : L) :=
  reciprocal (1+num t*(a*a)) (by
    intro z x
    simp only [map_add,map_one,map_mul,num_val,←pow_two]
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht.le (sq_nonneg _)))
def numer (t : ℝ) (ht : 0 < t) (a : L) := a * denom t ht a

def label (i : I) : Kind → L
 | .denom => denom 1 zero_lt_one (first i)
 | .numer => numer 1 zero_lt_one (first i)
 | .still => second i
 | .target n => numer (decay n) (decay_pos n) (last i)

variable (z : Q) (x : Point) (h : Fields J) {t : ℝ} (ht : 0 < t) (a : L)

theorem denom_value : atQ z x (denom t ht a) = (1+t*(atQ z x a)^2)⁻¹ := by
  rw [denom,at_reciprocal,map_add,map_one,map_mul,num_val,map_mul,pow_two]

theorem numer_value : atQ z x (numer t ht a) = mark t (atQ z x a) := by
  rw [numer,map_mul,denom_value,mark,div_eq_mul_inv]

theorem denom_rate : dotQ z x h (denom t ht a) =
    -(2*t*atQ z x a*dotQ z x h a)/(1+t*(atQ z x a)^2)^2 := by
  simp only [denom,dot_reciprocal,dot_add,dot_mul,dot_one,dot_num,map_add,map_one,
    map_mul,num_val]
  ring

theorem numer_rate : dotQ z x h (numer t ht a) =
    factor t (atQ z x a) * dotQ z x h a := by
  rw [numer,dot_mul,denom_value,denom_rate,factor]
  field_simp
  ring

def liveU (z : Q) (i : I) (x : Point) := linear (vol z x) (F z i x)
def liveB (z : Q) (i : I) (x : Point) := fixedPart (vol z x) (F z i x)
def liveY (z : Q) (i : I) (x : Point) := target (vol z x) (F z i x)
def liveA (z : Q) (i : I) (x : Point) := sat (F z i x)

theorem point_value (i : I) (k : Kind) :
    atQ z x (label i k) =
    input (liveU z i) (liveB z i) (liveY z i) (k,x) := by
  cases k with
  | denom => rw [label,denom_value,at_first,one_mul,input,clip,one_div]; rfl
  | numer => rw [label,numer_value,at_first]; rfl
  | still => rw [label,at_second]; rfl
  | target n => rw [label,numer_value,at_last]; rfl

theorem point_rate (i : I) (k : Kind) :
    dotQ z x (push z i) (label i k) =
    change (liveU z i) (liveY z i) (liveA z i) (k,x) := by
  cases k with
  | denom =>
    rw [label,denom_rate,dot_first,at_first,change,liveU,slope0,mark,clip]
    field_simp
    ring
  | numer =>
    rw [label,numer_rate,dot_first,at_first,change,liveU,speed0,slope0,mark,clip,factor]
    field_simp
    ring
  | still => rw [label,dot_second]; rfl
  | target n => rw [label,numer_rate,dot_last,at_last]; rfl

theorem point_bounds (i : I) (k : Kind) :
    |atQ z x (label i k)| ≤ cap k ∧ |dotQ z x (push z i) (label i k)| ≤ cap k := by
  rw [point_value,point_rate]
  exact caps (U:=liveU z i) (Y:=liveY z i) (a:=liveA z i) (b:=liveB z i)
    (fun y => sat_pos (F_pos z i y))
    (fun y => sat_pos (mul_pos (mul_pos (vol_pos z y) (vol_pos z y)) (F_pos z i y))) (k,x)

#print axioms point_value
#print axioms point_rate
#print axioms point_bounds
end Bounded
end Kinetic
end ADM.MovingGauge.Horizontal

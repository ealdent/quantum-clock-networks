import LapsePhaseBessel

/-! # Real Cayley recurrence for an arbitrary smooth ratio -/
noncomputable section
namespace ADM.LapseShell.Phase
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Quantum
open scoped Real
set_option maxRecDepth 3400

variable (b : R)

theorem good (x : Point) : eval x (1 + b*b) ≠ 0 := by
  rw [map_add,map_one,map_mul]
  exact (add_pos_of_pos_of_nonneg zero_lt_one (mul_self_nonneg _)).ne'

def rotor : Turn where
  x := (1 - b*b) * reciprocal (1 + b*b) (good b)
  y := (b+b) * reciprocal (1 + b*b) (good b)
  unit := by
    let d := reciprocal (1 + b*b) (good b)
    calc
      _ = ((1+b*b)*d)*((1+b*b)*d) := by unfold d; ring
      _ = 1 := by rw [show (1+b*b)*d = 1 from mul_reciprocal _ _,one_mul]

theorem turn_x : b * (1 + (rotor b).x) = (rotor b).y := by
  let d := reciprocal (1 + b*b) (good b)
  change b * (1 + (1 - b*b)*d) = (b+b)*d
  calc
    _ = b * ((1 + b*b)*d + (1 - b*b)*d) := by rw [show (1+b*b)*d = 1 from mul_reciprocal _ _]
    _ = _ := by ring

theorem turn_y : b * (rotor b).y = 1 - (rotor b).x := by
  let d := reciprocal (1 + b*b) (good b)
  change b * ((b+b)*d) = 1 - (1 - b*b)*d
  calc
    _ = (1 + b*b)*d - (1 - b*b)*d := by ring
    _ = _ := by rw [show (1+b*b)*d = 1 from mul_reciprocal _ _]

theorem turn_step (n : ℕ) :
    let t := rotor b
    b * (co t n + co t (n+1)) = si t (n+1) - si t n ∧
    b * (si t n + si t (n+1)) = co t n - co t (n+1) := by
  intro t
  have hc : b * (1+t.x) = t.y := turn_x b
  have hs : b * t.y = 1 - t.x := turn_y b
  rw [co_step,si_step]
  constructor
  · calc
      _ = b*(1+t.x)*co t n - b*t.y*si t n := by ring
      _ = _ := by rw [hc,hs]; ring
  · calc
      _ = b*(1+t.x)*si t n + b*t.y*co t n := by ring
      _ = _ := by rw [hc,hs]; ring

def model : Cayley 1 R where
  L := 1
  M _ := b
  w := waves (rotor b)
  cos k i := by
    rw [one_mul]
    change b * (co _ (k 0) + co _ (next k i 0)) = si _ (next k i 0) - si _ (k 0)
    rw [next_zero]
    exact (turn_step b (k 0)).1
  sin k i := by
    rw [one_mul]
    change b * (si _ (k 0) + si _ (next k i 0)) = co _ (k 0) - co _ (next k i 0)
    rw [next_zero]
    exact (turn_step b (k 0)).2
#print axioms good
#print axioms turn_x
#print axioms turn_y
#print axioms turn_step

end ADM.LapseShell.Phase

import RadialTTFinite

/-! # Euclidean Dirichlet data for three nonzero tensor frequencies -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

structure Triple where
  x : ℝ
  y : ℝ
  z : ℝ
  hx : 0 < x
  hy : 0 < y
  hz : 0 < z

namespace Triple
variable (T : Triple)

def sum := T.x + T.y + T.z
def pairs := T.x*T.y + T.y*T.z + T.z*T.x
def prod := T.x*T.y*T.z
def slope := T.prod/T.sum
def offset := (T.pairs+T.slope)/T.sum
def shape := T.sum-T.offset

theorem positive : 0 < T.sum := add_pos (add_pos T.hx T.hy) T.hz
theorem ne : (T.sum:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr T.positive.ne'

theorem slope_eq : T.slope*T.sum = T.prod := div_mul_cancel₀ _ T.positive.ne'
theorem offset_eq : T.offset*T.sum = T.pairs+T.slope := div_mul_cancel₀ _ T.positive.ne'

theorem shape_eq : T.shape = T.sum - T.pairs/T.sum - T.prod/T.sum^2 := by
  unfold shape offset slope
  have h := T.positive
  field_simp
  ring

theorem shape_pos : 0 < T.shape := by
  have h := T.positive
  rw [shape_eq]
  field_simp
  unfold sum pairs prod
  have := T.hx
  have := T.hy
  have := T.hz
  ring_nf
  positivity

end Triple

variable (T : Triple)

def denominator (z : ℂ) := (1+T.x*z)*(1+T.y*z)*(1+T.z*z)

def packet (z : ℂ) := profile T.x z * profile T.y z * profile T.z z

theorem polynomial (z : ℂ) : denominator T z =
    1 + T.sum*z + T.pairs*z^2 + T.prod*z^3 := by
  unfold denominator Triple.sum Triple.pairs Triple.prod
  push_cast
  ring

theorem combined (z : ℂ) :
    packet T z = denominator T z * Complex.exp (-(T.sum:ℂ)*z) := by
  unfold packet profile denominator Triple.sum
  push_cast
  rw [show -((T.x:ℂ)+T.y+T.z)*z = -(T.x:ℂ)*z + -(T.y:ℂ)*z + -(T.z:ℂ)*z by ring,
    Complex.exp_add,Complex.exp_add]
  ring

#print axioms Triple.shape_pos
#print axioms polynomial
#print axioms combined

end ADM.Quantum.HJ.TensorCubic

import SliceHorizonReused

/-! # The actual calibrated pulses form a two-direction Weyl system -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal.Horizon
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
open HJ.Flow
open Tidal.Fock (Space ground embed ground_norm)
variable {c d t u z y ε e : ℝ}
abbrev Op := Space →L[ℂ] Space

def circle (a : ℝ) := Complex.exp ((a:ℂ)*Complex.I)

theorem circle_zero : circle 0 = 1 := by simp [circle]

theorem circle_pi : circle π = -1 := Complex.exp_pi_mul_I

theorem circle_norm (a : ℝ) : ‖circle a‖ = 1 := Complex.norm_exp_ofReal_mul_I a

theorem circle_add (a b : ℝ) : circle (a+b) = circle a * circle b := by
  simp only [circle,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem pulse_plus {T : R} (h : Spacelike T) (F : Data) (a b : ℝ) :
    pulse h F (a+b) = pulse h F a * pulse h F b :=
  Tidal.Fock.Pulse.U_add (creator_sum h F) (creator_zero _ _) a b

theorem pulse_off {T : R} (h : Spacelike T) (F : Data) : pulse h F 0 = 1 :=
  Tidal.Fock.Pulse.U_zero (creator_sum h F) (creator_zero _ _)

/-- The two controllable directions are measured in units of the
    calibrated detector pulse and the reference pulse respectively. -/
structure Pairing (θ : ℝ) where
  A : ℝ → Op
  B : ℝ → Op
  a0 : A 0 = 1
  b0 : B 0 = 1
  addA : ∀ r t, A (r+t) = A r * A t
  addB : ∀ r t, B (r+t) = B r * B t
  normA : ∀ r x, ‖A r x‖ = ‖x‖
  normB : ∀ r x, ‖B r x‖ = ‖x‖
  exchange : ∀ r t, A r * B t = circle (r*t*θ) • (B t * A r)

def angle (T : R) (i : Index) (F : Data) := -(avg (dot F (wave T i)) / 8)

def pairing {T V : R} (h : Spacelike T) (k : Spacelike V) (i : Index) (F : Data) :
    Pairing (angle T i F) where
  A r := pulse h (inverseAt T F) (r/16)
  B r := pulse k (wave V (flipIndex i)) (r/(probeFactor i))
  a0 := by rw [zero_div,pulse_off]
  b0 := by rw [zero_div,pulse_off]
  addA r t := by rw [add_div,pulse_plus]
  addB r t := by rw [add_div,pulse_plus]
  normA _ _ := pulse_norm _ _ _ _
  normB _ _ := pulse_norm _ _ _ _
  exchange r t := by
    rw [pulse_exchange,response_probe]
    unfold circle angle
    congr 2
    push_cast
    have hp : (probeFactor i:ℂ) ≠ 0 := by exact_mod_cast probeFactor_ne i
    field_simp
    ring
#print axioms circle_zero
#print axioms circle_pi
#print axioms circle_norm
#print axioms circle_add
#print axioms pulse_plus
#print axioms pulse_off

end ADM.Slice.GraphFlux.ProperNormal.Horizon

import Formal.ClockFreeClockIntrinsic

/-!
Every diagonal block of the normalized zero projector is featureless. A coherence between two positions equals the path product, up to a single known scale.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FreeClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open UnitaryAverage (BasisChange)
open WalkProbe (Bit Qubit act Probe home Reduced)
open scoped Matrix ComplexConjugate
variable {V E D X : Type} {r x y : V} {a b : E} {u v : List E}
variable {F : E → D → D} {z : D} [Fintype X] {M : E → Mat X} {T : V → Mat X}
variable {G : V → E → V → Prop}
open WalkClock

open scoped ComplexOrder MatrixOrder
variable [Fintype V] [Fintype E] {ψ : V × X → ℂ}

def block (ρ : Mat (V × X)) (y x : V) : Mat X := fun i j => ρ (y,i) (x,j)

def scale (V X : Type) [Fintype V] [Fintype X] : ℂ :=
  (Fintype.card X : ℂ)⁻¹ * (Fintype.card V : ℂ)⁻¹

omit [Fintype E] in
theorem observed (T : V → Mat X) (x y : V) :
    block (law T) y x = scale V X • (T y * (T x)ᴴ) := by
  ext i j
  simp only [block,law,proj,Matrix.smul_apply,smul_eq_mul,scale,mul_assoc]
  rfl

omit [Fintype E] in
theorem marginal (t : Frame G M T) (x : V) :
    block (law T) x x = scale V X • (1 : Mat X) := by
  rw [observed,inverse (t.isometry x)]

omit [Fintype E] in
theorem coherence (t : Frame G M T) (a : Walk G x y u) :
    block (law T) y x = scale V X • productOf M u := by
  rw [observed,t.ratio a]

omit [Fintype E] in
theorem trace [Nonempty X] (t : Frame G M T) (x : V) :
    (block (law T) x x).trace = (Fintype.card V : ℂ)⁻¹ := by
  rw [marginal t x,Matrix.trace_smul,Matrix.trace_one,scale,smul_eq_mul,mul_comm,
    ← mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_mul]

def relative (ρ : Mat (V × X)) (y x : V) : Mat X :=
  (scale V X)⁻¹ • block ρ y x

omit [Fintype E] in
theorem transport [Nonempty X] (t : Frame G M T) (a : Walk G x y u) :
    relative (law T) y x = productOf M u := by
  have m : scale V X ≠ 0 := mul_ne_zero
    (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) (inv_ne_zero (nz x))
  rw [relative,coherence t a,smul_smul,inv_mul_cancel₀ m,one_smul]

omit [Fintype E] in
theorem exchange [Nonempty X] (t : Frame G M T) (s : Undirected G) (f : Controls M)
    (a : Walk G x y u) : relative (law T) x y = (relative (law T) y x)ᴴ := by
  rw [transport t (turn s a),transport t a,reversal f]

end ClockNetwork.FreeClock

import Formal.ClockFreeClockProjection

/-!
The unpinned law is intrinsic. An orthogonal projection with the prescribed fixed space is unique even if computed in a different chart or at a different root.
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

structure Spectral (J P : Mat X) : Prop where
  adjoint : Pᴴ = P
  square : P * P = P
  space : ∀ ψ, J *ᵥ ψ = 0 ↔ P *ᵥ ψ = ψ

theorem matrix_ext {A B : Mat X} (e : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v => e v)

theorem Spectral.annihilate {J P : Mat X} (u : Spectral J P) : J * P = 0 := by
  apply matrix_ext
  intro v
  rw [Matrix.zero_mulVec,← Matrix.mulVec_mulVec,u.space,Matrix.mulVec_mulVec,u.square]

theorem Spectral.into {J P Q : Mat X} (u : Spectral J P) (v : Spectral J Q) : P * Q = Q := by
  apply matrix_ext
  intro z
  rw [← Matrix.mulVec_mulVec,← u.space,Matrix.mulVec_mulVec,v.annihilate,Matrix.zero_mulVec]

theorem Spectral.unique {J P Q : Mat X} (u : Spectral J P) (v : Spectral J Q) : P = Q := by
  have h := congrArg Matrix.conjTranspose (v.into u)
  rw [Matrix.conjTranspose_mul,v.adjoint,u.adjoint,u.into v] at h
  exact h.symm

theorem spectral (t : Frame G M T) (c : Connected G r) : Spectral (H G M) (proj T) :=
  ⟨(proj_pos T).isHermitian,square t r,fun _ => range t c⟩

def law (T : V → Mat X) : Mat (V × X) :=
  (Fintype.card X : ℂ)⁻¹ • proj T

omit [Fintype E] in
theorem prepared [Nonempty X] (t : Frame G M T) (r : V) : State (law T) := by
  refine ⟨(proj_pos T).smul (reciprocal _),?_⟩
  rw [law,Matrix.trace_smul,dimension t r,smul_eq_mul,inv_mul_cancel₀]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem stationary (t : Frame G M T) (c : Connected G r) :
    H G M * law T = 0 ∧ law T * H G M = 0 := by
  have a := (spectral t c).annihilate
  have b := congrArg Matrix.conjTranspose a
  rw [Matrix.conjTranspose_mul,(spectral t c).adjoint,
    show (H G M)ᴴ = H G M from (positive G M).isHermitian,Matrix.conjTranspose_zero] at b
  rw [law,Matrix.mul_smul,Matrix.smul_mul,a,b,smul_zero]
  exact ⟨rfl,rfl⟩

end ClockNetwork.FreeClock

import Formal.ClockFreeClockLift

/-!
The projection onto the zero-energy space has a fixed trace, independent of the number of positions. It is constructed without a choice of a blank input.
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

def proj (T : V → Mat X) : Mat (V × X) :=
  (Fintype.card V : ℂ)⁻¹ • (lift T * (lift T)ᴴ)

theorem reciprocal (m : ℕ) : 0 ≤ (m : ℂ)⁻¹ := by
  rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.nonneg_iff]
  simp

omit [Fintype E] in
theorem proj_pos (T : V → Mat X) : (proj T).PosSemidef := by
  exact (Matrix.posSemidef_self_mul_conjTranspose _).smul (reciprocal _)

omit [Fintype E] [Fintype X] in
theorem nz (r : V) : (Fintype.card V : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨r⟩).ne'

omit [Fintype E] in
theorem acts (t : Frame G M T) (r : V) (z : X → ℂ) :
    proj T *ᵥ (lift T *ᵥ z) = lift T *ᵥ z := by
  rw [Matrix.mulVec_mulVec,proj,Matrix.smul_mul,Matrix.mul_assoc,gram t,Matrix.mul_smul,
    Matrix.mul_one,smul_smul,inv_mul_cancel₀ (nz r),one_smul]

omit [Fintype E] in
theorem square (t : Frame G M T) (r : V) : proj T * proj T = proj T := by
  have a : proj T * lift T = lift T := by
    rw [proj,Matrix.smul_mul,Matrix.mul_assoc,gram t,Matrix.mul_smul,
      Matrix.mul_one,smul_smul,inv_mul_cancel₀ (nz r),one_smul]
  calc
    _ = (Fintype.card V : ℂ)⁻¹ • (proj T * lift T * (lift T)ᴴ) := by
      rw [Matrix.mul_assoc,← Matrix.mul_smul]; rfl
    _ = _ := by rw [a]; rfl

omit [Fintype E] in
theorem dimension (t : Frame G M T) (r : V) : (proj T).trace = Fintype.card X := by
  rw [proj,Matrix.trace_smul,Matrix.trace_mul_comm,gram t,Matrix.trace_smul,Matrix.trace_one,
    smul_smul,inv_mul_cancel₀ (nz r),one_smul]

theorem range (t : Frame G M T) (c : Connected G r) :
    H G M *ᵥ ψ = 0 ↔ proj T *ᵥ ψ = ψ := by
  rw [span t c]
  constructor
  · rintro ⟨z,rfl⟩
    exact acts t r z
  intro s
  refine ⟨(Fintype.card V : ℂ)⁻¹ • ((lift T)ᴴ *ᵥ ψ),s.symm.trans ?_⟩
  rw [proj,Matrix.smul_mulVec,Matrix.mulVec_smul,Matrix.mulVec_mulVec]

end ClockNetwork.FreeClock

import Formal.ClockWalkProbeTrace

/-!
Divide the raw matrices by √5. Each resulting gate is self-adjoint, unitary and its own inverse. The order of a list is the usual matrix product order, so the first traversed edge is the last letter.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WalkProbe
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open UnitaryAverage (BasisChange)
open scoped Matrix ComplexConjugate
variable {x y : ℂ} {a b : ZMod 5} {i j : Fin 4} {l : List (Fin 4)}

def scale : ℂ := (Real.sqrt 5 : ℂ)

theorem scale_real : conj scale = scale := Complex.conj_ofReal _

theorem scale_square : scale * scale = 5 := by
  rw [scale,← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem positive : scale ≠ 0 := by
  intro w
  have q := scale_square
  rw [w,zero_mul] at q
  norm_num at q

def gate (i : Letter) : Mat Bit := scale⁻¹ • raw i

theorem hermitian (i : Letter) : (gate i)ᴴ = gate i := by
  rw [gate,Matrix.conjTranspose_smul,raw_star,star_inv₀]
  rw [show star scale = scale from scale_real]

theorem self (i : Letter) : gate i * gate i = 1 := by
  rw [gate,Matrix.smul_mul,Matrix.mul_smul,raw_square,smul_smul,smul_smul,← scale_square,
    ← mul_inv,inv_mul_cancel₀ (mul_ne_zero positive positive),one_smul]

theorem valid (i : Letter) : BasisChange (gate i) := by
  rw [BasisChange,hermitian,self]
  ext x y
  by_cases h : x = y <;> simp [Matrix.one_apply,h]

variable {E : Type}

def act (M : E → Mat Bit) : List E → Qubit → Qubit
  | [], z => z
  | a :: w, z => M a *ᵥ act M w z

theorem append (M : E → Mat Bit) (u v : List E) (z : Qubit) :
    act M (u++v) z = act M u (act M v z) := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,act,act,ih]

theorem linear (M : E → Mat Bit) (u : List E) (z : Qubit) (c : ℂ) :
    act M u (c • z) = c • act M u z := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [act,act,ih,Matrix.mulVec_smul]

theorem scaled (l : List Letter) : run l = scale^l.length • act gate l home := by
  induction l with
  | nil => simp [act,run]
  | cons i l ih =>
    rw [run,ih,Matrix.mulVec_smul,act,gate,Matrix.smul_mulVec,List.length_cons,pow_succ,
      smul_smul,mul_assoc,mul_inv_cancel₀ positive,mul_one]

end ClockNetwork.WalkProbe

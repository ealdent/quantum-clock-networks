import NormalVirial
import Mathlib.Tactic.Module

/-! # Symmetric observables and their Heisenberg action on a common domain -/
noncomputable section
namespace ADM.Quantum.NormalField
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 180000

variable {D E : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev Op (D : Type*) [AddCommGroup D] [Module ℂ D] := Module.End ℂ D

def move (A B : Op D) : Op D := Complex.I • (A * B - B * A)

theorem move_apply (A B : Op D) (x : D) :
    move A B x = Complex.I • (A (B x) - B (A x)) := rfl

theorem move_swap (A B : Op D) : move A B = -move B A := by
  unfold move
  rw [← smul_neg,neg_sub]

theorem move_zero (A : Op D) : move A 0 = 0 := by simp [move]
theorem zero_move (A : Op D) : move 0 A = 0 := by simp [move]

theorem move_add (A B C : Op D) : move A (B + C) = move A B + move A C := by
  simp only [move,mul_add,add_mul,smul_sub,smul_add]
  abel

theorem add_move (A B C : Op D) : move (A+B) C = move A C + move B C := by
  simp only [move,mul_add,add_mul,smul_sub,smul_add]
  abel

theorem move_smul (A : Op D) (c : ℂ) (B : Op D) : move A (c • B) = c • move A B := by
  simp only [move,smul_mul_assoc,mul_smul_comm,← smul_sub]
  rw [smul_comm]

theorem smul_move (c : ℂ) (A B : Op D) : move (c • A) B = c • move A B := by
  simp only [move,smul_mul_assoc,mul_smul_comm,← smul_sub]
  rw [smul_comm]

theorem move_move (A B C : Op D) :
    move (move A B) C = move A (move B C) - move B (move A C) := by
  simp only [move,smul_mul_assoc,mul_smul_comm,mul_sub,sub_mul,mul_assoc,smul_sub]
  abel

theorem through {A C : Op D} (h : move A C = 0) (B : Op D) :
    move (move A B) C = move A (move B C) := by rw [move_move,h,move_zero,sub_zero]

variable {J : D →ₗ[ℂ] E} {A B : Op D}

theorem Sym.add (a : Sym J A) (b : Sym J B) : Sym J (A+B) := by
  intro x y
  rw [LinearMap.add_apply,map_add,inner_add_left,a,b,LinearMap.add_apply,map_add,inner_add_right]

theorem Sym.scale (a : Sym J A) (c : ℂ) (hc : conj c = c) : Sym J (c • A) := by
  intro x y
  rw [LinearMap.smul_apply,map_smul,inner_smul_left,hc,a,
    LinearMap.smul_apply,map_smul,inner_smul_right]

theorem Sym.move (a : Sym J A) (b : Sym J B) : Sym J (NormalField.move A B) := by
  intro x y
  rw [move_apply,move_apply,map_smul,map_sub,map_smul,map_sub,inner_smul_left,
    inner_smul_right,inner_sub_left,inner_sub_right,a,b,b,a,Complex.conj_I]
  ring

theorem recover {A B : Op D} {x : D} {y : D} (e : move A B x = y) :
    A (B x) = B (A x) - Complex.I • y := by
  rw [← e,move_apply,smul_smul,Complex.I_mul_I,neg_smul,one_smul]
  abel

#print axioms move_apply
#print axioms move_swap
#print axioms move_zero
#print axioms zero_move
#print axioms move_add
#print axioms add_move
#print axioms move_smul
#print axioms smul_move
#print axioms move_move
#print axioms through
#print axioms Sym.add
#print axioms Sym.scale
#print axioms Sym.move
#print axioms recover
end ADM.Quantum.NormalField

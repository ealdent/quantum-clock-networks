import TensorPacketIndex

/-! # The residual integrated coefficient after removing the first correction -/
noncomputable section
namespace ADM.Quantum.Response.Order.TensorSeries
open TorusSpace Wheeler HJ Retarded
open Finset
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1200000


variable (c : ℝ) (N : R)

theorem squareSource_slots (n : ℕ) :
    ∑ i ∈ antidiagonal n, pairAt N (slot c (i.1+1)) (slot c (i.2+1)) =
      squareSource c N n := by
  have step (j : ℕ) : slot c (j+1+1) = tail c j := slot_tail c j
  match n with
  | 0 =>
    simp only [Finset.Nat.antidiagonal_zero,sum_singleton,zero_add,slot_one,map_zero,
      squareSource,HJExp.energy]
  | 1 =>
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [Finset.Nat.antidiagonal_zero,sum_singleton,slot_one,map_zero,
      LinearMap.zero_apply,zero_add,squareSource,HJExp.energy,mul_zero,zero_smul]
  | n+2 =>
    rw [Finset.Nat.sum_antidiagonal_succ,Finset.Nat.sum_antidiagonal_succ']
    simp only [slot_one,map_zero,LinearMap.zero_apply,zero_add,step,
      squareSource,HJExp.energy,mul_zero,zero_smul]

theorem slotQuad_split (n : ℕ) :
    slotQuad c N (n+2) = mixedSource c N n + squareSource c N n := by
  rw [slotQuad,Finset.Nat.sum_antidiagonal_succ,Finset.Nat.sum_antidiagonal_succ',
    slot_zero,slot_tail,squareSource_slots,←add_assoc,
    HJ.sym N (tail c n) (correction c 0),mixedSource,two_smul ℝ]

theorem linear_zero (hc : c ≠ 0) :
    linearSource c N 0 + pairAt N (correction c 0) (correction c 0) = 0 := by
  have e := slot_equation c N hc 0
  rwa [slotQuad,Finset.Nat.antidiagonal_zero,sum_singleton,slot_zero] at e

theorem linear_one : linearSource c N 1 = 0 := by
  have h : tail c 1 = 0 := tail_odd c 0
  rw [linearSource,h,map_zero,smul_zero]

theorem source_zero (hc : c ≠ 0) (n : ℕ) :
    linearSource c N (n+2) + mixedSource c N n + squareSource c N n = 0 := by
  rw [add_assoc,←slotQuad_split]
  exact slot_equation c N hc _

#print axioms squareSource_slots
#print axioms slotQuad_split
#print axioms source_zero
end ADM.Quantum.Response.Order.TensorSeries

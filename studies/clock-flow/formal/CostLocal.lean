import ClockFlow.CostBits
import Mathlib.Tactic.FieldSimp

/-! Recover all operators of a qubit from one gap solution and
the original cost. No products here denote elapsed evolution. -/
noncomputable section
namespace ClockFlow.Rungs
open Matrix Finset
variable {n N : ℕ}

abbrev Qubit := Matrix Bool Bool ℂ

def diagonalPart (K X : Op N) (w : ℝ) (a b : ℂ) :=
  ((a+b)/2) • (1 : Op N) + ((a-b)/(2*(w:ℂ))) • (X*K*X-K)

def localOp (K X : Op N) (w : ℝ) (M : Qubit) :=
  diagonalPart K X w (M false false) (M true true) +
  diagonalPart K X w (M false true) (M true false) * X

def Xbit (k : Fin n) := switchOp (2^n) (2^k.val)

theorem Xbit_apply (k : Fin n) (i j : Fin (2^n)) :
    Xbit k i j = if bitMate k i = j then 1 else 0 := by
  exact switch_entry (by positivity : 0 < 2^k.val)
    (bit_divisors.mpr ⟨k.val,k.isLt,rfl⟩) i j

theorem shift_cost (k : Fin n) (i j : Fin (2^n)) :
    (Xbit k * cost (2^n) * Xbit k) i j =
    if i=j then ((bitMate k i).val:ℂ) else 0 := by
  have h : bitMate k (bitMate k i)=i := involutive _ _ i
  conv_lhs => rw [mul_apply]
  simp only [cost,mul_diagonal,Xbit_apply,ite_mul,one_mul,zero_mul,
    sum_ite_eq,mem_univ,if_true,h]
  simp [mul_ite]

theorem signed_step (k : Fin n) (i : Fin (2^n)) :
    ((bitMate k i).val:ℂ)-i.val = if (splitBit k i).1 then -(2:ℂ)^k.val else 2^k.val := by
  change ((partner (2^k.val) i.val : ℕ):ℂ)-i.val =
    if i.val.testBit k.val then -(2:ℂ)^k.val else 2^k.val
  by_cases h : low (2^k.val) i.val
  · have u := (low_bit _ _).mp h
    simp [partner,h,u]
  have u : i.val.testBit k.val = true := by
    simpa [Bool.not_eq_false] using mt (low_bit _ _).mpr h
  have w : 2^k.val ≤ i.val := le_of_not_gt fun v => h (first v)
  simp [partner,h,u,Nat.cast_sub w]

theorem diagonalLocal (k : Fin n) (a b : ℂ) (i j : Fin (2^n)) :
    diagonalPart (cost _) (Xbit k) ((2:ℝ)^k.val) a b i j =
    if i=j then (if (splitBit k i).1 then b else a) else 0 := by
  simp only [diagonalPart,add_apply,smul_apply,smul_eq_mul,one_apply,sub_apply,
    shift_cost,Complex.ofReal_pow,Complex.ofReal_ofNat]
  rw [cost,diagonal_apply]
  by_cases h : i=j
  · rw [if_pos h,if_pos h,if_pos h,signed_step]
    have z : (2:ℂ)^k.val ≠ 0 := pow_ne_zero _ (by norm_num)
    split_ifs <;> field_simp <;> ring
  simp [h]

theorem actual_qubit (k : Fin n) (M : Qubit) (i j : Fin (2^n)) :
    localOp (cost _) (Xbit k) (2^k.val) M i j =
    if (splitBit k i).2=(splitBit k j).2 then M (splitBit k i).1 (splitBit k j).1 else 0 := by
  have h : (i=j) ↔ (splitBit k i).1=(splitBit k j).1 ∧
      (splitBit k i).2=(splitBit k j).2 :=
    (splitBit k).injective.eq_iff.symm.trans Prod.ext_iff
  have e : (bitMate k i=j) ↔ (!(splitBit k i).1)=(splitBit k j).1 ∧
      (splitBit k i).2=(splitBit k j).2 := by
    rw [← (splitBit k).injective.eq_iff,flip_register,Prod.ext_iff]
  simp only [localOp,add_apply,mul_apply,diagonalLocal,ite_mul,zero_mul,
    sum_ite_eq,mem_univ,if_true,Xbit_apply,h,e]
  cases a : (splitBit k i).1 <;> cases b : (splitBit k j).1 <;>
    by_cases c : (splitBit k i).2=(splitBit k j).2 <;> simp [c]

end ClockFlow.Rungs

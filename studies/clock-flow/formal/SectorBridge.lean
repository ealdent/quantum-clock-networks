import ClockFlow.SectorUnitary
import ClockFlow.CostIntrinsic
import Mathlib.Tactic.LinearCombination

/-! Directly test the recovered local operators on the physical sector
of the two-cost model. The qubit coordinates here are the eigenvectors
of its recovered flip. -/
noncomputable section
namespace ClockFlow.Rungs
open Matrix Finset Cells
variable {N n : ℕ}

def signMatrix : Qubit := Matrix.of fun i j => if i=true ∧ j=true then -1 else 1

def encode (M : Qubit) := ((1:ℂ)/2) • (signMatrix * M * signMatrix)

theorem encode_inverse (M : Qubit) : encode (encode M) = M := by
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;> simp [encode,mul_apply,signMatrix] <;> ring

theorem column (M : Qubit) (j : Bool) :
    encode M false j + encode M true j =
    M false false + if j then - M false true else M false true := by
  cases j <;> simp [encode,mul_apply,signMatrix] <;> ring

def onSite (k : Fin n) (M : Qubit) :=
  localOp (cost _) (Xbit k) (2^k.val) (encode M)

theorem column_site (k : Fin n) (M : Qubit) (j : Fin (2^n)) :
    ∑ i, onSite k M i j =
    M false false + if (splitBit k j).1 then - M false true else M false true := by
  rw [← column]
  unfold onSite
  rw [← Equiv.sum_comp (splitBit k).symm (fun i =>
    localOp (cost _) (Xbit k) (2^k.val) (encode M) i j),Fintype.sum_prod_type]
  simp [actual_qubit,add_comm]

def Preserves (A : Op N) := flat N * A * ground N = 0

theorem constant_column (p : 0<N) (A : Op N) :
    Preserves A ↔ ∀ u v, (∑ i, A i u) = ∑ i, A i v := by
  have e (i j : Fin N) : (flat N * A) i j = (N:ℂ)⁻¹ * ∑ k, A k j := by
    simp [mul_apply,flat,mul_sum]
  have z : (N:ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr p.ne')
  let i : Fin N := ⟨0,p⟩
  rw [Preserves,ground,mul_sub,mul_one,sub_eq_zero]
  constructor
  · intro h u v
    have eq : (flat N * A * flat N) i u = (flat N * A * flat N) i v := by
      simp [mul_apply,flat]
    rw [← h,e,e] at eq
    exact mul_left_cancel₀ z eq
  intro h
  apply Matrix.ext
  intro j k
  have m : ∀ l, (flat N * A) j l = (flat N * A) j k := fun l => by rw [e,e,h l k]
  conv_rhs => rw [mul_apply]
  calc
    _ = (flat N * A) j k * (∑ l, flat N l k) := by
      have t : (∑ l, flat N l k) = 1 := by
        simp [flat,mul_inv_cancel₀ (by exact_mod_cast p.ne' : (N:ℂ) ≠ 0)]
      rw [t,mul_one]
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl fun l _ => by rw [m l]

theorem local_preserves (k : Fin n) (M : Qubit) :
    Preserves (onSite k M) ↔ M false true = 0 := by
  rw [constant_column (by positivity)]
  simp only [column_site]
  constructor
  · intro h
    let a (b : Bool) := (splitBit k).symm (b, fun _ => false)
    have e := h (a false) (a true)
    simp [a] at e
    linear_combination e / 2
  intro h u v
  simp [h]

theorem cell_test (k : Fin n) (M : Qubit) :
    Preserves (onSite k M) ↔ Legal (puncture (fun _ : {j : Fin n // j≠k} => false)) M := by
  rw [local_preserves,one_site]

end ClockFlow.Rungs

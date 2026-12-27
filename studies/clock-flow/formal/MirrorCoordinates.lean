import ClockFlow.MirrorRates

/-! Two-dimensional reflections with prescribed real diagonal entries. -/
noncomputable section
namespace ClockFlow.MirrorRegion
open Matrix Finset Conserving
open Order (archive)
open Tag (weight complete balance ket)
open Recall (pairing symmetric diagonal_pair scaled difference sub_value sum_value)
open MirrorOrder (here error rival)
open Separated (remote)
open Unseen (forget)
open scoped ComplexOrder ComplexConjugate MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {K T : L → Operator I}
  {S : Operator (I × J)} {U V R A B X Y M N P : Operator I} {C E : Operator J}
  {p q r a b c : ℝ}

def spin (p : ℝ) (z : ℂ) : Operator Bool :=
  Matrix.of fun i j => if i then (if j then -(p:ℂ) else z)
    else (if j then conj z else (p:ℂ))

theorem adj (p : ℝ) (z : ℂ) : (spin p z)ᴴ=spin p z := by
  ext i j : 1
  cases i <;> cases j <;> simp [spin]

theorem spin_unit {z : ℂ} (h : p^2+Complex.normSq z=1) :
    spin p z ∈ unitary (Operator Bool) := by
  have a : (p:ℂ)^2+conj z*z=1 := by
    rw [← Complex.normSq_eq_conj_mul_self]
    exact_mod_cast h
  have b : spin p z*spin p z=1 := by
    ext i j : 1
    cases i <;> cases j <;> simp [spin,Matrix.mul_apply] <;>
      first | (linear_combination a) | ring
  apply unitary.mem_iff.mpr
  change (spin p z)ᴴ*spin p z=1 ∧ spin p z*(spin p z)ᴴ=1
  rw [adj]
  exact ⟨b,b⟩

end ClockFlow.MirrorRegion

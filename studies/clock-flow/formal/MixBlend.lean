import ClockFlow.MixFull
import ClockFlow.RelativeMixer

/-! A balanced change of basis reads the difference
between two diagonal entries from two off-diagonal entries. -/
noncomputable section
namespace ClockFlow.Mixing
open Matrix Finset Cells TwoSite
open scoped ComplexConjugate
variable {I : Type*} [DecidableEq I] [Fintype I]
open RelativeCode
variable {C : Kit I} {i j : I} {A U : Local I}

def balancedGate (i j : I) : Local I := plane i j
  (Matrix.of fun a b => if a && b then -root else root)

theorem top_row (i j k : I) (U : Local I) :
    (balancedGate i j * U) i k = root*U i k+root*U j k := by
  simpa [balancedGate,Matrix.mulVec,dotProduct] using
    plane_row i j (Matrix.of fun a b => if a && b then -root else root)
      (fun l => U l k) i

theorem next_row (n : i≠j) (k : I) (U : Local I) :
    (balancedGate i j * U) j k = root*U i k-root*U j k := by
  simpa [balancedGate,Matrix.mulVec,dotProduct,n.symm,sub_eq_add_neg] using
    plane_row i j (Matrix.of fun a b => if a && b then -root else root)
      (fun l => U l k) j

omit [Fintype I] in
theorem blend_adj (n : i≠j) : (balancedGate i j)ᴴ=balancedGate i j := by
  ext a b : 1
  by_cases e : a=b
  · subst b
    by_cases u : a=i <;> by_cases v : a=j <;>
      simp [balancedGate,plane,root_real,u,v,n,Ne.symm]
  by_cases u : a=i <;> by_cases v : a=j <;>
    by_cases w : b=i <;> by_cases x : b=j <;>
      simp_all [balancedGate,plane,root_real,Ne.symm]

theorem blend_unit (n : i≠j) : Reversible (balancedGate i j) := by
  rw [Reversible,blend_adj n,and_self]
  ext a b : 1
  by_cases p : a=i
  · subst a
    rw [top_row]
    by_cases v : i=b <;> by_cases w : j=b <;>
      simp [balancedGate,plane,one_apply,root_sq,v,w,n,Ne.symm] <;> norm_num
    exact False.elim (n (v.trans w.symm))
  by_cases q : a=j
  · subst a
    rw [next_row n]
    by_cases v : i=b <;> by_cases w : j=b <;>
      simp [balancedGate,plane,one_apply,root_sq,v,w,n,Ne.symm] <;> norm_num
    exact False.elim (n (v.trans w.symm))
  rw [Matrix.mul_apply,sum_eq_single a]
  · simp [balancedGate,plane,p,q,one_apply]
  · intro x _ h
    simp [balancedGate,plane,p,q,Ne.symm h]
  simp

theorem blend (n : i≠j) (d : link C i j) : Made C (balancedGate i j) := by
  apply produce (blend_unit n)
  intro a b z
  by_cases s : a=b
  · subst b; exact .refl _
  by_cases u : a=i ∧ b=j
  · rw [u.1,u.2]; exact d
  by_cases v : a=j ∧ b=i
  · rw [v.1,v.2]; exact d.symm
  apply False.elim
  apply z
  by_cases k : a=i <;> by_cases w : a=j <;>
    simp_all [balancedGate,plane,Ne.symm]

end ClockFlow.Mixing

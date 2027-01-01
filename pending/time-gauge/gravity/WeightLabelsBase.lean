import HJSpace

/-! # Half-integral dilation weights on integrated labels

The weight condition is imposed on the integrated functional, so it is
invariant under replacing a label by another with the same integral.
-/
noncomputable section
namespace ADM.Quantum.Weight
open TorusSpace Wheeler HJ
set_option synthInstance.maxHeartbeats 185000
set_option maxHeartbeats 850000

def Eigen (a : L) (c : ℝ) : Prop := scaleAt (ofLabel a) = c • ofLabel a

def Odd (a : L) : Prop := ∃ m : ℤ, Eigen a ((m:ℝ) + 1/2)

theorem Odd.nonzero {a : L} (h : Odd a) : ∃ c : ℝ, c ≠ 0 ∧ Eigen a c := by
  obtain ⟨m,hm⟩ := h
  refine ⟨_,?_,hm⟩
  rcases le_or_gt 0 m with he | he
  · have hp : 0 ≤ (m:ℝ) := by exact_mod_cast he
    linarith
  · have hn : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    linarith

#print axioms Odd.nonzero
end ADM.Quantum.Weight

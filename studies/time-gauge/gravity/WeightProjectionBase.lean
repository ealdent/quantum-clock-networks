import WeightOrigin

/-! # The projection on labels for the zero-weight sector

An integrated eigenlabel admits a nonzero weight and weight zero
simultaneously exactly when its integrated functional vanishes.
-/
noncomputable section
namespace ADM.Quantum.Weight
open TorusSpace Wheeler HJ Wheeler.Poly
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 180000

def Active (a : L) : Prop := ∃ c : ℝ, c ≠ 0 ∧ Eigen a c

def projection (z : Q) (a : L) : ℝ := by
  classical
  exact if Active a then 0 else region.calculus.value z a

theorem active_zero (z : Q) {a : L} (h : Active a) : projection z a = 0 := by
  simp only [projection, if_pos h]

theorem Active.vanish {a : L} (h : Active a) (h0 : Eigen a 0) : ofLabel a = 0 := by
  obtain ⟨c,hc,e⟩ := h
  have hz := e.symm.trans h0
  rw [zero_smul] at hz
  exact (smul_eq_zero.mp hz).resolve_left hc

theorem survives (z : Q) {a : L} (h : Eigen a 0) :
    projection z a = region.calculus.value z a := by
  by_cases ha : Active a
  · rw [active_zero z ha, ← ofLabel_eval, ha.vanish h]
    rfl
  · simp only [projection, if_neg ha]

#print axioms active_zero
#print axioms Active.vanish
#print axioms survives
end ADM.Quantum.Weight

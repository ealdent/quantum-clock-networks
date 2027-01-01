import ResponseNormal

/-! # Commutator identities on the common domain -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

variable (A B C : Op) (z : ℂ)

theorem skew : br A B = -br B A := by
  apply LinearMap.ext
  intro p
  rw [br_apply,LinearMap.neg_apply,br_apply,neg_sub]

theorem left_add : br (A+B) C = br A C + br B C := by
  apply LinearMap.ext
  intro p
  simp only [br_apply,LinearMap.add_apply,map_add]
  abel

theorem right_add : br A (B+C) = br A B + br A C := by
  apply LinearMap.ext
  intro p
  simp only [br_apply,LinearMap.add_apply,map_add]
  abel

theorem left_sub : br (A-B) C = br A C - br B C := by
  apply LinearMap.ext
  intro p
  simp only [br_apply,LinearMap.sub_apply,map_sub]
  abel

theorem right_sub : br A (B-C) = br A B - br A C := by
  apply LinearMap.ext
  intro p
  simp only [br_apply,LinearMap.sub_apply,map_sub]
  abel

theorem left_smul : br (z • A) B = z • br A B := by
  apply LinearMap.ext
  intro p
  simp only [br_apply,LinearMap.smul_apply,map_smul,smul_sub]

theorem right_smul : br A (z • B) = z • br A B := by
  apply LinearMap.ext
  intro p
  simp only [br_apply,LinearMap.smul_apply,map_smul,smul_sub]

theorem left_zero : br 0 A = 0 := by
  simp [br]
  exact sub_self (0 : Op)
theorem right_zero : br A 0 = 0 := by
  simp [br]
  exact sub_self (0 : Op)

theorem jacobi : br (br A B) C = br (br A C) B + br A (br B C) := by
  apply LinearMap.ext
  intro p
  simp only [br_apply,LinearMap.add_apply,map_sub]
  abel

theorem swap_right (e : br B C = 0) : br (br A B) C = br (br A C) B := by
  rw [jacobi,e,right_zero,add_zero]

theorem commute_coeff (x : ℝ) (a b : L) : br (coeffOp x a) (mult b) = 0 := by
  rw [coeffOp,left_smul,br_mult,smul_zero]

#print axioms skew
#print axioms left_add
#print axioms right_add
#print axioms left_smul
#print axioms right_smul
#print axioms jacobi
#print axioms swap_right

end ADM.Quantum.Response

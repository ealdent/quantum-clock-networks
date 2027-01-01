import GowdyVolumeUVOppositeBase

/-! # Complementary one-mode generators on the number kets -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open scoped Topology InnerProductSpace
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
open Product (Op)
open scoped ComplexConjugate

/-- The second column is the parity conjugate of the first. -/
def oppKet (j : ℕ) : Oscillator := (-1:ℂ)^j • parity (positionKet j)

theorem opp_ket_deriv (j : ℕ) (g : ℝ) :
    HasDerivAt (fun t => opp t (ket j)) (opp g ((Complex.I/2) • oppKet j)) g := by
  let P := parity.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  have hd := P.hasFDerivAt.comp_hasDerivAt g
    ((push_ket_deriv j g).fun_const_smul ((-1:ℂ)^j))
  change HasDerivAt (fun t => parity ((-1:ℂ)^j • push t (ket j)))
    (parity ((-1:ℂ)^j • push g ((Complex.I/2) • positionKet j))) g at hd
  simp only [opp_apply,parity_ket,map_smul,oppKet,parity_sq] at hd ⊢
  rw [smul_comm]
  exact hd

private theorem sign_sq (j : ℕ) : (-1:ℂ)^j * (-1:ℂ)^j = 1 := by
  rw [← mul_pow,neg_mul_neg,one_mul,one_pow]

private theorem sign_lower (j : ℕ) :
    (-1:ℂ)^j * ((j:ℂ) * (-1:ℂ)^(j-1)) = -(j:ℂ) := by
  cases j with
  | zero => simp
  | succ j =>
    rw [Nat.add_sub_cancel,pow_succ, mul_left_comm, mul_right_comm, sign_sq]
    ring

private theorem sign_upper (j : ℕ) :
    (-1:ℂ)^j * (((j:ℂ)+1) * (-1:ℂ)^(j+1)) = -((j:ℂ)+1) := by
  rw [pow_succ,mul_left_comm,← mul_assoc ((-1:ℂ)^j) ((-1:ℂ)^j),sign_sq]
  ring

theorem position_add_opp (j : ℕ) :
    positionKet j + oppKet j = (4*(j:ℂ)+2) • ket j := by
  have he : (-1:ℂ)^j * ((2*(j:ℂ)) * (-1:ℂ)^j) = 2*(j:ℂ) := by
    rw [mul_left_comm,sign_sq,mul_one]
  simp only [oppKet,positionKet,map_add,map_smul,parity_ket,smul_add,smul_smul]
  rw [sign_lower,sign_upper,he,sign_sq]
  module

theorem position_next (j : ℕ) : ⟪ket (j+1),positionKet j⟫_ℂ = (j:ℂ)+1 := by
  change coordinate (j+1) _ = _
  rw [coordinate_apply,positionKet_row]
  simp [ket_apply,show j+1+1 ≠ j by omega]

#print axioms oppKet
#print axioms opp_ket_deriv
#print axioms position_add_opp
#print axioms position_next

end ADM.Gowdy.VolumeUV

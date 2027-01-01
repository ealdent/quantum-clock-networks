import GowdyVolumeUVChartPair
import GowdyVolumeUVAffineSquare
import GowdyVolumeUVKickLip

/-! # The uncentered shear is generated on number states by the quadrature square -/

noncomputable section
namespace ADM.Gowdy.VolumeUV
open Weyl (phase phase_add phase_zero)
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 3200

/-- The uncentered tridiagonal column on the balanced oscillator. -/
def positionKet (j : ℕ) : Oscillator :=
  ((j:ℂ) • ket (j-1) + (2 * (j:ℂ)) • ket j + ((j:ℂ)+1) • ket (j+1)) + ket j

theorem positionPair_square : Scale.positionPair = Mode.square + 1 := by
  rw [Mode.square,sub_add_cancel,pow_two,pow_two,Scale.positionPair]

theorem positionPair_charge :
    Scale.positionPair * Mode.charge = Mode.charge * Scale.positionPair := by
  rw [positionPair_square,add_mul,mul_add,one_mul,mul_one,Mode.square_charge]

private theorem ket_lower (j k : ℕ) :
    (j:ℂ) * ket (j-1) k = ((k:ℂ)+1) * ket j (k+1) := by
  cases j with
  | zero => simp [ket_apply]
  | succ j =>
    by_cases h : k = j
    · subst k
      simp [ket_apply]
    · simp [ket_apply,h]

theorem positionKet_row (j k : ℕ) :
    positionKet j k = 2 * (k:ℂ) * ket j k + (k:ℂ) * ket j (k-1) +
      ((k:ℂ)+1) * ket j (k+1) + ket j k := by
  have hk (i l : ℕ) : ket i l = ket l i := by simp [ket_apply,eq_comm]
  have he : 2 * (j:ℂ) * ket j k = 2 * (k:ℂ) * ket j k := by
    by_cases h : k = j <;> simp [ket_apply,h]
  simp only [positionKet,lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [ket_lower j k,hk (j+1) k,← ket_lower k j,hk (k-1) j,he]
  abel

/-- Both canonical quadratures act before restricting to the charge-zero sector. -/
theorem positionKet_embed (j : ℕ) :
    embed (positionKet j) = Scale.positionPair (embed (ket j)) := by
  rw [positionPair_square,LinearMap.add_apply,Module.End.one_apply,embed,embed,Mode.square_diagonal]
  funext ⟨k,l⟩
  by_cases h : k = l
  · subst l
    simp only [Mode.diagonal_apply,Pi.add_apply,positionKet_row]
  · simp [Pi.add_apply,Mode.diagonal,h]

theorem push_from_centered (g : ℝ) (x : Oscillator) :
    push g x = phase (g/2) • centered g x := by
  rw [centered_apply,smul_smul,← phase_add,show g/2 + -g/2 = 0 by ring,phase_zero,one_smul]

theorem push_ket_deriv (j : ℕ) (g : ℝ) :
    HasDerivAt (fun t => push t (ket j)) (push g ((Complex.I/2) • positionKet j)) g := by
  have hv : (Complex.I/2) • positionKet j =
      kickVelocity j + (Complex.I/2) • ket j := by rw [positionKet,smul_add,kickVelocity]
  have hp := VolumeSubtract.phase_deriv ((hasDerivAt_id' g).div_const 2)
  simp only [push_from_centered]
  refine (hp.smul (centered_ket_deriv j g)).congr_deriv ?_
  rw [hv,map_add,smul_add,map_smul,smul_smul]
  rw [show (((1:ℝ)/2:ℝ):ℂ) * Complex.I = Complex.I/2 by push_cast; ring]

theorem push_generator (j : ℕ) :
    embed (deriv (fun t => push t (ket j)) 0) =
      (Complex.I/2) • Scale.positionPair (embed (ket j)) := by
  rw [(push_ket_deriv j 0).deriv,push_zero,embed_smul,positionKet_embed]

theorem push_overlap_injective :
    Function.Injective (fun g : ℝ => ⟪ket 0,push g (ket 0)⟫_ℂ) := by
  intro g h he
  simp only [push_overlap,inv_inj,sub_right_inj] at he
  have hgh : Complex.I * (g:ℂ) = Complex.I * (h:ℂ) :=
    (div_left_inj' (by norm_num : (2:ℂ) ≠ 0)).mp he
  exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hgh)

theorem push_injective : Function.Injective push := by
  intro g h he
  apply push_overlap_injective
  simp only [he]

#print axioms positionKet
#print axioms positionPair_square
#print axioms positionPair_charge
#print axioms positionKet_row
#print axioms positionKet_embed
#print axioms push_from_centered
#print axioms push_ket_deriv
#print axioms push_generator
#print axioms push_overlap_injective
#print axioms push_injective

end ADM.Gowdy.VolumeUV

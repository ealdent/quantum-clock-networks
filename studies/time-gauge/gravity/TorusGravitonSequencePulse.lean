import TorusGravitonSequenceBase

/-! # A bounded meter pulse and its action on approximate eigenvectors -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Sequence
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick.Infinite (End)
open Sample (Hilbert signal)

variable {ι κ : Type} [Fintype ι] [Fintype κ] {v w x y : Hilbert} {M : End}
  {a b d δ ε t s h T : ℝ} {n : ℕ}


def phase (t : ℝ) := Complex.exp ((t:ℂ) * Complex.I)
theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

def rotation (t : ℝ) : Motion where
  toFun v := phase t • v
  invFun v := (phase t)⁻¹ • v
  map_add' _ _ := smul_add _ _ _
  map_smul' k v := smul_comm _ k v
  left_inv v := inv_smul_smul₀ (norm_ne_zero_iff.mp ((phase_norm t).trans_ne one_ne_zero)) v
  right_inv v := smul_inv_smul₀ (norm_ne_zero_iff.mp ((phase_norm t).trans_ne one_ne_zero)) v
  norm_map' v := by change ‖phase t • v‖ = ‖v‖; rw [norm_smul,phase_norm,one_mul]

def theta (y : ℝ) := Real.pi/4 - y/2

/-- The auxiliary pulse time is the signed phase angle of a calibrated
instrument. It is independent of the unknown clock time. -/
def pulse (M : End) : Motion := by
  classical
  exact if hm : IsSelfAdjoint M then
    let P : TorusUnitary.Path Hilbert := ⟨fun _ => M,continuous_const,fun _ => hm⟩
    (P.evolve (1/2) 0 1).trans (rotation (Real.pi/4))
  else LinearIsometryEquiv.refl ℂ Hilbert

theorem pulse_error (hm : IsSelfAdjoint M) (v : Hilbert) (y : ℝ) :
    ‖pulse M v - phase (theta y) • v‖ ≤ ‖M v - (y:ℂ) • v‖/2 := by
  let P : TorusUnitary.Path Hilbert := ⟨fun _ => M,continuous_const,fun _ => hm⟩
  let z := Complex.exp (-Complex.I * ((1/2:ℝ):ℂ) * (y:ℂ))
  have h : ‖z • v - P.U (1/2) 0 1 v‖ ≤ ‖M v - (y:ℂ) • v‖/2 := by
    have ha := AntiWick.Infinite.Ray.approximate_phase P (1/2) zero_le_one (fun _ => y)
      continuousOn_const v (ε:=‖M v - (y:ℂ) • v‖) (fun _ _ => le_rfl)
    simp only [intervalIntegral.integral_const,sub_zero,one_smul,abs_of_pos
      (show (0:ℝ) < 1/2 by norm_num),norm_one,mul_one] at ha
    rw [show (1:ℝ)/2 * ‖M v - (y:ℂ) • v‖ = ‖M v - (y:ℂ) • v‖/2 by ring] at ha
    exact ha
  have hz : phase (theta y) = phase (Real.pi/4) * z := by
    unfold theta phase z
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [pulse,dif_pos hm,hz,mul_smul]
  change ‖phase (Real.pi/4) • P.U (1/2) 0 1 v - phase (Real.pi/4) • (z • v)‖ ≤ _
  rw [← smul_sub,norm_smul,phase_norm,one_mul,norm_sub_rev]
  exact h

theorem pulse_back_error (hm : IsSelfAdjoint M) (v : Hilbert) (y : ℝ) :
    ‖(pulse M).symm v - conj (phase (theta y)) • v‖ ≤ ‖M v - (y:ℂ) • v‖/2 := by
  let z := phase (theta y)
  have he : conj z * z = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_norm,one_pow,Complex.ofReal_one]
  have hs := pulse_error hm v y
  rw [← (pulse M).norm_map ((pulse M).symm v - _),map_sub,
    LinearIsometryEquiv.apply_symm_apply,map_smul,norm_sub_rev]
  have hx : conj z • pulse M v - v = conj z • (pulse M v - z • v) := by
    rw [smul_sub,smul_smul,he,one_smul]
  rw [hx,norm_smul,Complex.norm_conj,phase_norm,one_mul]
  exact hs

#print axioms pulse_error
#print axioms pulse_back_error

end ADM.Quantum.Osgood.Pair.Sequence

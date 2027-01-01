import GowdyVolumeInfluenceBase

/-! # Unitary frames for commutator derivatives

Fixing the frame at the differentiation point removes the inner
Hamiltonian action there. Only the double commutator remains.
-/
noncomputable section
namespace ADM.Gowdy.VolumeInfluence
open Filter Set VolumeProp
open ADM.Quantum.TorusUnitary
attribute [local instance] Path.realE
open scoped ComplexConjugate
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι : Type*}


theorem pull_derivative (M : Model E) (k a b : ℝ) (T : E →L[ℂ] E) :
    HasDerivAt (fun s => pull M k s b T)
      ((-Complex.I) • comm (ham M k a) (pull M k a b T)) a := by
  let P := path M k⁻¹
  have h := ((P.U_derivative 1 b a).mul_const T).mul (P.U_reverse_derivative 1 a b)
  change HasDerivAt (fun s => P.U 1 b s * T * P.U 1 s b)
    (P.generator 1 a * P.U 1 b a * T * P.U 1 a b +
      P.U 1 b a * T * -(P.U 1 a b * P.generator 1 a)) a at h
  have hg : P.generator 1 a = (-Complex.I) • ham M k a := by
    rw [Path.generator,Complex.ofReal_one,mul_one]
    rfl
  simp only [pull_path]
  rw [hg,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,mul_neg,← sub_eq_add_neg,
    mul_smul_comm,mul_smul_comm,← smul_sub] at h
  simp only [comm,mul_assoc] at h ⊢
  exact h

/-- Rotate a variable observable by the unitary from a reference point s. -/
def frame (P : Path E) (s t : ℝ) (Y : E →L[ℂ] E) : E →L[ℂ] E :=
  P.U 1 t s * Y * P.U 1 s t

private theorem frame_le (P : Path E) (s t : ℝ) (Y : E →L[ℂ] E) :
    ‖frame P s t Y‖ ≤ ‖Y‖ := by
  calc
    _ ≤ ‖P.U 1 t s * Y‖ * ‖P.U 1 s t‖ := norm_mul_le _ _
    _ ≤ ‖P.U 1 t s * Y‖ := mul_le_of_le_one_right (norm_nonneg _) (P.U_norm_le 1 s t)
    _ ≤ ‖P.U 1 t s‖ * ‖Y‖ := norm_mul_le _ _
    _ ≤ ‖Y‖ := mul_le_of_le_one_left (norm_nonneg _) (P.U_norm_le 1 t s)

theorem frame_norm (P : Path E) (s t : ℝ) (Y : E →L[ℂ] E) :
    ‖frame P s t Y‖ = ‖Y‖ := by
  refine le_antisymm (frame_le P s t Y) ?_
  have hi : frame P t s (frame P s t Y) = Y := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [frame,ContinuousLinearMap.mul_apply,Path.U_inverse]
  simpa only [hi] using frame_le P t s (frame P s t Y)

theorem pull_norm (M : Model E) (k a b : ℝ) (T : E →L[ℂ] E) :
    ‖pull M k a b T‖ = ‖T‖ := by
  rw [pull_path]
  exact frame_norm (path M k⁻¹) a b T

private theorem jacobi {D : Type*} [Ring D] (X H Y : D) :
    -(H * comm X Y) + comm X (comm H Y) + comm X Y * H = comm (comm X H) Y := by
  unfold comm
  noncomm_ring

/-- The differentiating frame needs to match the Hamiltonian only at s. -/
theorem frame_derivative (P : Path E) (s : ℝ) (X : E →L[ℂ] E)
    {A : ℝ → E →L[ℂ] E}
    (hA : HasDerivAt A ((-Complex.I) • comm (P.H s) (A s)) s) :
    HasDerivAt (fun t => frame P s t (comm X (A t)))
      ((-Complex.I) • comm (comm X (P.H s)) (A s)) s := by
  have hc : HasDerivAt (fun t => comm X (A t))
      ((-Complex.I) • comm X (comm (P.H s) (A s))) s := by
    simpa only [comm,mul_smul_comm,smul_mul_assoc,← smul_sub] using
      (hA.const_mul X).sub (hA.mul_const X)
  have h := ((P.U_reverse_derivative 1 s s).mul hc).mul (P.U_derivative 1 s s)
  change HasDerivAt (fun t => frame P s t (comm X (A t)))
    ((-(P.U 1 s s * P.generator 1 s) * comm X (A s) +
      P.U 1 s s * ((-Complex.I) • comm X (comm (P.H s) (A s)))) * P.U 1 s s +
      P.U 1 s s * comm X (A s) * (P.generator 1 s * P.U 1 s s)) s at h
  rw [Path.U_self,Path.generator,Complex.ofReal_one,mul_one,one_mul,one_mul,
    mul_one,one_mul,mul_one,neg_mul,smul_mul_assoc,mul_smul_comm,← smul_neg,
    ← smul_add,← smul_add,jacobi] at h
  exact h

#print axioms pull_derivative
#print axioms frame
#print axioms frame_norm
#print axioms pull_norm
#print axioms frame_derivative

end ADM.Gowdy.VolumeInfluence

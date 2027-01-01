import SliceLandauCurve

/-! # A double-commutator obstruction for a bounded quantum metric -/
noncomputable section
namespace ADM.Slice

open Quantum.TorusUnitary (Path)
attribute [local instance] Quantum.TorusUnitary.Path.realE

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private def orbit (A : Path E) (H : E →L[ℂ] E) (t : ℝ) :=
  A.U 1 t 0 * H * A.U 1 0 t

private theorem orbit_le (A : Path E) (H : E →L[ℂ] E) (t : ℝ) :
    ‖orbit A H t‖ ≤ ‖H‖ := by
  calc
    _ ≤ ‖A.U 1 t 0 * H‖ * ‖A.U 1 0 t‖ := norm_mul_le _ _
    _ ≤ ‖A.U 1 t 0 * H‖ := mul_le_of_le_one_right (norm_nonneg _) (A.U_norm_le 1 0 t)
    _ ≤ ‖A.U 1 t 0‖ * ‖H‖ := norm_mul_le _ _
    _ ≤ ‖H‖ := mul_le_of_le_one_left (norm_nonneg _) (A.U_norm_le 1 t 0)

/-- Both factors vary. The derivative on the source side has the opposite sign. -/
private theorem orbit_deriv (A : Path E) (H : E →L[ℂ] E) (t : ℝ) :
    HasDerivAt (orbit A H)
      (orbit A ((-Complex.I) • (H * A.H t - A.H t * H)) t) t := by
  have hd := ((A.U_reverse_derivative 1 t 0).mul_const H).mul (A.U_derivative 1 0 t)
  change HasDerivAt (orbit A H)
    (-(A.U 1 t 0 * A.generator 1 t) * H * A.U 1 0 t +
      A.U 1 t 0 * H * (A.generator 1 t * A.U 1 0 t)) t at hd
  rw [neg_mul,neg_mul,add_comm,← sub_eq_add_neg,← mul_assoc,← sub_mul,
    mul_assoc (A.U 1 t 0),mul_assoc (A.U 1 t 0) (A.generator 1 t),← mul_sub,
    Quantum.TorusUnitary.Path.generator,Complex.ofReal_one,mul_one,
    mul_smul_comm,smul_mul_assoc,← smul_sub] at hd
  exact hd

/-- Landau's inequality along the unitary orbit of a general bounded operator.
Only the operator generating the orbit is required to be self-adjoint. -/
theorem landau (H : E →L[ℂ] E) {Y : E →L[ℂ] E} (hY : IsSelfAdjoint Y) :
    ‖H * Y - Y * H‖^2 ≤ 2 * ‖H‖ * ‖Y * (H * Y - Y * H) - (H * Y - Y * H) * Y‖ := by
  let A : Path E := ⟨fun _ => Y,continuous_const,fun _ => hY⟩
  let D := H * Y - Y * H
  let Z := (-Complex.I) • D
  let W := (-Complex.I) • (Z * Y - Y * Z)
  have hd (t : ℝ) : HasDerivAt (orbit A H) (orbit A Z t) t := orbit_deriv A H t
  have hw (t : ℝ) : HasDerivAt (orbit A Z) (orbit A W t) t := orbit_deriv A Z t
  have hz : ‖orbit A Z 0‖ = ‖D‖ := by
    unfold Z
    rw [orbit,A.U_self,one_mul,mul_one,norm_smul,norm_neg,Complex.norm_I,one_mul]
  have he : ‖W‖ = ‖Y * D - D * Y‖ := by
    unfold W Z
    rw [norm_smul,norm_neg,Complex.norm_I,one_mul,smul_mul_assoc,mul_smul_comm,
      ← smul_sub,norm_smul,norm_neg,Complex.norm_I,one_mul,norm_sub_rev]
  have h := landau_curve hd hw (orbit_le A H) (orbit_le A W)
  rw [hz,he] at h
  exact h

theorem landau_zero (H : E →L[ℂ] E) {Y : E →L[ℂ] E} (hY : IsSelfAdjoint Y)
    (hc : Commute Y (H * Y - Y * H)) : H * Y - Y * H = 0 := by
  have h := landau H hY
  rw [hc.eq,sub_self,norm_zero,mul_zero] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))

/-- Any part of the generator that commutes with the metric can be
subtracted from its norm budget. In particular this removes scalar offsets. -/
theorem landau_centered (H : E →L[ℂ] E) {Y K : E →L[ℂ] E} (hY : IsSelfAdjoint Y)
    (hK : Commute K Y) :
    ‖H * Y - Y * H‖^2 ≤
      2 * ‖H - K‖ * ‖Y * (H * Y - Y * H) - (H * Y - Y * H) * Y‖ := by
  have he : (H - K) * Y - Y * (H - K) = H * Y - Y * H := by
    rw [sub_mul,mul_sub,hK.eq]
    abel
  simpa only [he] using landau (H - K) hY

/-- Stability with respect to an approximate first commutator W.
No commutativity assumption is imposed on the comparison operator. -/
theorem landau_near (H W : E →L[ℂ] E) {Y : E →L[ℂ] E} (hY : IsSelfAdjoint Y) :
    ‖H * Y - Y * H‖^2 ≤ 2 * ‖H‖ *
      (‖Y * W - W * Y‖ + 2 * ‖Y‖ * ‖H * Y - Y * H - W‖) := by
  let D := H * Y - Y * H
  have he : Y * D - D * Y = Y * W - W * Y + (Y * (D - W) - (D - W) * Y) := by
    rw [mul_sub Y D W,sub_mul D W Y]
    abel
  refine (landau H hY).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  change ‖Y * D - D * Y‖ ≤ _
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  exact ((norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))).trans_eq
    (by rw [mul_comm ‖D - W‖,← two_mul,← mul_assoc])

theorem landau_near_commuting (H : E →L[ℂ] E) {Y W : E →L[ℂ] E} (hY : IsSelfAdjoint Y)
    (hW : Commute Y W) :
    ‖H * Y - Y * H‖^2 ≤ 4 * ‖H‖ * ‖Y‖ * ‖H * Y - Y * H - W‖ := by
  refine (landau_near H W hY).trans_eq ?_
  rw [hW.eq,sub_self,norm_zero,zero_add]
  ring

#print axioms landau_centered
#print axioms landau_near
#print axioms landau_near_commuting
#print axioms landau
#print axioms landau_zero

end ADM.Slice

import Frontiers.path_capacity.extensions.DateSlope
import Frontiers.path_capacity.extensions.DateMoments

/-! Convert a Bures-angle budget into approximate energy predictors.
No QFI or differentiability hypothesis on the optimizing unitaries. -/
namespace ModularTime.Physical
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo SignalRead MeasureTheory Real DateBit
open scoped MatrixOrder ComplexOrder RealInnerProductSpace ComplexConjugate
noncomputable section
variable {d : ℕ} {C : Clock d} {L : ℝ}

theorem unit_left (W : CMat (Fin d)) (U : Frame (Fin d)) :
    ‖ket (U.val * W)‖ = ‖ket W‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,lift_trace,lift_trace,
    conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ U.valᴴ,left,Matrix.mul_one]

theorem unit_right (W : CMat (Fin d)) (U : Frame (Fin d)) :
    ‖ket (W * U.val)‖ = ‖ket W‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,lift_trace,lift_trace,
    trace_mul_comm (W*U.val)ᴴ,conjTranspose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc _ U.val U.valᴴ,right,Matrix.mul_one,trace_mul_comm]

theorem dual_frame (U : Frame (Fin d)) : U.valᴴ ∈ unitary (CMat (Fin d)) :=
  unitary.star_mem U.property

theorem unit_sub (W : CMat (Fin d)) (Z U : Frame (Fin d)) :
    ‖ket ((Z.val-Z.valᴴ)*W - W*(U.valᴴ-U.val))‖ ≤ 2 * ‖ket (Z.val * W * U.val - W)‖ := by
  let F := Z.val * W * U.val - W
  have e : (Z.val-Z.valᴴ)*W - W*(U.valᴴ-U.val) = F * U.valᴴ + Z.valᴴ * F := by
    unfold F
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc _ U.val,
      right,Matrix.mul_one,← Matrix.mul_assoc,← Matrix.mul_assoc,left,Matrix.one_mul]
    abel
  rw [e]
  change ‖ket (F * U.valᴴ) + ket (Z.valᴴ * F)‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [unit_left F ⟨_,dual_frame Z⟩,unit_right F ⟨_,dual_frame U⟩,two_mul]

theorem normalized (R : Orbit C) : R.init.trace = 1 := by
  simp [trace,diag_apply,R.diag,← Complex.ofReal_sum,C.total]

variable [NeZero d] (R : Orbit C) {W : CMat (Fin d)}

theorem chord_unit (h : W * Wᴴ = R.init) (t : ℝ) :
    ∃ U : Frame (Fin d), ‖ket (C.propagator t * W * U.val - W)‖ ≤ R.step t := by
  obtain ⟨U,e⟩ := unitary_polar (Wᴴ * (C.propagator t * W))
  rw [PathMoments.trace_norm,h,transport,h,Matrix.mul_assoc] at e
  let Y := C.propagator t * W * U.val
  have s : ‖ket W‖ = 1 := ket_unit _ (by rw [h,normalized])
  have q : ‖ket Y‖ = 1 := by
    unfold Y
    rw [unit_right,unit_left W ⟨_,C.unitary t⟩,s]
  have b : ⟪ket W,ket Y⟫ = root R.init (evolve C t R.init) :=
    (lift_trace W Y).trans e
  have f := abs_real_inner_le_norm (ket W) (ket Y)
  rw [s,q,mul_one] at f
  have z : ⟪ket W,ket Y⟫ = cos (R.step t) := by
    rw [Orbit.step,turn,← b,cos_arccos (abs_le.mp f).1 (abs_le.mp f).2]
  have l := chord _ _ s q z
  rw [norm_sub_rev] at l
  exact ⟨U,le_of_sq_le_sq l (arccos_nonneg _)⟩

end
end ModularTime.Physical

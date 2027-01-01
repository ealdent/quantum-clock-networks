import SliceFluxGraphRead

/-! # A single signed ray resolves the normal speed on every spacelike graph -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
theorem axial_slip (h : Spacelike T) (W : R) :
    slip T (b T W 1) (v T W 1) axial.val.1 =
      W * invRoot T * (normal T 0 - 1) := by
  have he : b T W 1 + adv (v T W 1) T = temporal T W * 1 := marked_time h W 1
  have hf : freq (basisVector 0) = 1 := axial_freq
  change slip T _ _ (basisVector 0) = _
  rw [slip_axis,he,hf,one_smul,v,temporal]
  ring

theorem axial_factor_ne (h : Spacelike T) (x : Point) :
    eval x (normal T 0) - 1 ≠ 0 := by
  have he := h x
  rw [mag,Fin.sum_univ_three,map_add,map_add,map_pow,map_pow,map_pow] at he
  intro hs
  rw [sub_eq_zero.mp hs] at he
  nlinarith [sq_nonneg (eval x (normal T 1)),sq_nonneg (eval x (normal T 2))]

theorem axial_cancel (h : Spacelike T) {W D : R}
    (he : slip T (b T W 1) (v T W 1) axial.val.1 =
      slip T (b T D 1) (v T D 1) axial.val.1) : W = D := by
  rw [axial_slip h,axial_slip h] at he
  apply eval_ext
  intro x
  have hs := congrArg (eval x) he
  simp only [map_mul,map_sub,map_one] at hs
  exact mul_right_cancel₀ (invRoot_pos h x).ne' (mul_right_cancel₀ (axial_factor_ne h x) hs)
#print axioms axial_slip
#print axioms axial_factor_ne
#print axioms axial_cancel

end ADM.Slice.GraphFlux.ProperNormal

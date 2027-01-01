import GowdyVolumeMin
import GowdyVolumeRotorLink

/-! # What zero kinetic energy implies on the cyclic rotor

The centered derivative forces invariance under a displacement by two
field steps. This leaves room for parity sectors on an even field mesh.
-/
noncomputable section
namespace ADM.Gowdy.VolumeTwoMin
open VolumeRotor VolumeMoving
open VolumeGraph (Lattice fixed square square_inner spacing spacing_pos)
open VolumeSubtract (Cut ground ground_lower)
open VolumeMin (modulus modulus_norm)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

theorem kinetic_zero {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {n : ℕ} [NeZero n] (L : Lattice n E) {x : E}
    (hx : T L x = 0) (i : ZMod n) : L.M i x = 0 := by
  have hz : (⟪x,T L x⟫_ℂ).re = 0 := by rw [hx,inner_zero_right,Complex.zero_re]
  have hp := (mul_pos (by positivity : 0 < 2*Real.pi) (spacing_pos n)).ne'
  rw [T,ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_right,
    Complex.re_ofReal_mul,ContinuousLinearMap.sum_apply,inner_sum,Complex.re_sum,
    mul_eq_zero,or_iff_right hp] at hz
  simp only [kinetic,ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re,
    square_inner,ContinuousLinearMap.mul_apply] at hz
  have hs := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))).mp hz i (Finset.mem_univ i)
  have hd := norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hs).2)
  rw [← L.up_down i (L.M i x),hd,map_zero]

variable {N m : ℕ} [NeZero N] [NeZero m] {δ η hbar : ℝ}
local notation "A" => lattice N m δ η hbar
local notation "w" => uniform (Config N m)

theorem T_uniform (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ) :
    T (lattice N m δ η hbar) (uniform (Config N m)) = 0 := by
  rw [T,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply]
  simp only [kinetic,ContinuousLinearMap.add_apply,square,ContinuousLinearMap.mul_apply,
    p_uniform,M_uniform,map_zero,add_zero,Finset.sum_const_zero,smul_zero]

omit [NeZero N] [NeZero m] in
theorem second_bump (i : ZMod N) :
    bump m 2 i = (kick i (0,1) + kick i (0,1) : Config N m) := by
  funext j
  by_cases h : j = i
  · simp [bump,kick_apply,h,one_add_one_eq_two]
  simp [bump,kick_apply,h]

theorem T_bump (hη : η ≠ 0) (hh : hbar ≠ 0) {x : Space N m}
    (hx : T A x = 0) (i : ZMod N) (c : Config N m) :
    x (c + bump m 2 i) = x c := by
  have hs : factor N η hbar ≠ 0 :=
    div_ne_zero hh (mul_ne_zero (mul_ne_zero two_ne_zero hη) (spacing_pos N).ne')
  have hf : -Complex.I * (factor N η hbar : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hs)
  have he := congrArg (fun y : Space N m => y (c + kick i (0,1))) (kinetic_zero A hx i)
  change (A).M i x (c + kick i (0,1)) = 0 at he
  rw [M_apply,add_sub_cancel_right,mul_eq_zero,or_iff_right hf,sub_eq_zero] at he
  rw [second_bump,← add_assoc]
  exact he

omit [NeZero N] [NeZero m] in
theorem jump_two (hm : 3 ≤ m) (hη : η ≠ 0) (i : ZMod N) (c : Config N m) :
    jump η 2 i c ≠ 0 := by
  apply mul_ne_zero hη
  intro he
  have hz := ZMod.injective_valMinAbs (Int.cast_injective (sub_eq_zero.mp he))
  exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hm
    ((ZMod.natCast_eq_zero_iff _ _).mp (add_eq_left.mp hz))

#print axioms kinetic_zero
#print axioms T_uniform
#print axioms second_bump
#print axioms T_bump
#print axioms jump_two
end ADM.Gowdy.VolumeTwoMin

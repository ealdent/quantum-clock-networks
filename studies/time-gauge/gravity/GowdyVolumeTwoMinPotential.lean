import GowdyVolumeTwoMinKinetic

/-! # The potential varies on every two-step orbit

A mixed difference of the potential across a neighbouring pair of
second-field sites is nonzero at every configuration. A potential
eigenvector with zero kinetic energy therefore vanishes.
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

variable {N m : ℕ} [NeZero N] [NeZero m] {δ η hbar : ℝ}
local notation "A" => lattice N m δ η hbar
local notation "w" => uniform (Config N m)

theorem local_diagonal (δ η hbar : ℝ) (i : ZMod N) (x : Space N m) (c : Config N m) :
    VolumeMoving.potential (lattice N m δ η hbar) i x c =
      (wall δ η 0 i c : ℂ) * x c := by
  rw [VolumeMoving.potential,weighted_edge,diff_q,square_diagonal,square_diagonal,
    ContinuousLinearMap.add_apply,PiLp.add_apply,diagonal_apply,diagonal_apply,
    wall,Real.exp_zero,one_pow,one_mul,Complex.ofReal_add,add_mul,add_comm]

theorem V_apply (δ η hbar : ℝ) (x : Space N m) (c : Config N m) :
    V (lattice N m δ η hbar) x c = (VolumeRotor.potential δ η 0 c : ℂ) * x c := by
  rw [V,ContinuousLinearMap.smul_apply,← Complex.coe_smul,PiLp.smul_apply,smul_eq_mul,
    ContinuousLinearMap.sum_apply,sum_apply,VolumeRotor.potential]
  conv_rhs => rw [Complex.ofReal_mul,Complex.ofReal_sum,mul_assoc,Finset.sum_mul]
  simp_rw [local_diagonal]

theorem level {x : Space N m} {r : ℝ} (hv : V A x = r • x)
    {c : Config N m} (hc : x c ≠ 0) : VolumeRotor.potential δ η 0 c = r := by
  rw [← Complex.coe_smul] at hv
  have he := congrArg (fun y : Space N m => y c) hv
  change V A x c = ((r:ℂ) • x) c at he
  rw [V_apply,PiLp.smul_apply,smul_eq_mul] at he
  exact Complex.ofReal_injective (mul_right_cancel₀ hc he)

theorem kinetic_potential (hN : 3 ≤ N) (hm : 3 ≤ m) (hη : η ≠ 0) (hh : hbar ≠ 0)
    {x : Space N m} {r : ℝ} (ht : T A x = 0) (hv : V A x = r • x) : x = 0 := by
  ext c
  change x c = 0
  by_contra hc
  have h := T_bump hη hh ht
  let i : ZMod N := 0
  have h₁ : x (c + bump m 2 i) ≠ 0 := by rw [h]; exact hc
  have h₂ : x (c + bump m 2 (i+1)) ≠ 0 := by rw [h]; exact hc
  have h₃ : x (c + bump m 2 i + bump m 2 (i+1)) ≠ 0 := by rw [h]; exact h₁
  have he := potential_cross hN δ η 0 2 i c
  rw [level hv h₃,level hv h₁,level hv h₂,level hv hc,sub_self] at he
  have hne : (-2 : ℝ) * N * Real.exp (readQ δ i c)^2 ≠ 0 := by
    have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    exact mul_ne_zero (mul_ne_zero (by norm_num) hn.ne') (pow_ne_zero _ (Real.exp_pos _).ne')
  exact mul_ne_zero (mul_ne_zero hne (jump_two hm hη i c)) (jump_two hm hη (i+1) c) he.symm

#print axioms local_diagonal
#print axioms V_apply
#print axioms level
#print axioms kinetic_potential
end ADM.Gowdy.VolumeTwoMin

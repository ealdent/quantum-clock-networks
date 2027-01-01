import GowdyVolumeTwoMinPotential

/-! # Exclusion of common moving-coordinate minimizers on the full rotor

A common minimizer has a modulus minimizing both operators. Subtracting
the eigenvalue equations for that modulus gives a potential eigenvector,
hence a kinetic eigenvector. Its overlap with the kinetic zero mode
forces the latter eigenvalue to vanish.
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

section Algebra
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem two_equations {B D : E →L[ℂ] E} {x v : E}
    (hs : IsSelfAdjoint B) (hv : B v = 0) (hx : (⟪x,v⟫_ℂ).re ≠ 0)
    {a b r s : ℝ} (hab : a ≠ b)
    (ha : B x + a • D x = r • x) (hb : B x + b • D x = s • x) :
    B x = 0 ∧ ∃ q : ℝ, D x = q • x := by
  have h : (a-b) • D x = (r-s) • x := by
    rw [sub_smul,sub_smul,← ha,← hb,add_sub_add_left_eq_sub]
  let q := (a-b)⁻¹ * (r-s)
  have hd : D x = q • x := by
    unfold q
    rw [mul_smul,← h,inv_smul_smul₀ (sub_ne_zero.mpr hab)]
  have he : B x = (r-a*q) • x := by
    rw [sub_smul,mul_smul,← hd,← ha,add_sub_cancel_right]
  have ht : ⟪B x,v⟫_ℂ = ⟪x,B v⟫_ℂ := hs.isSymmetric x v
  rw [hv,inner_zero_right,he,← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal] at ht
  have hz := congrArg Complex.re ht
  rw [Complex.re_ofReal_mul,Complex.zero_re] at hz
  exact ⟨by rw [he,(mul_eq_zero.mp hz).resolve_right hx,zero_smul],q,hd⟩

end Algebra

variable {N m : ℕ} [NeZero N] [NeZero m] {δ η hbar : ℝ}
local notation "A" => lattice N m δ η hbar
local notation "w" => uniform (Config N m)

theorem modulus_ground {x : Space N m} (hx : x ≠ 0) {t : ℝ}
    (h : (⟪x,C A t x⟫_ℂ).re ≤ ground (model A) t * ‖x‖^2) :
    T A (modulus x) + (Real.exp t)^2 • V A (modulus x) =
      ground (model A) t • modulus x := by
  have hn : modulus x ≠ 0 := norm_ne_zero_iff.mp (by rw [modulus_norm]; exact norm_ne_zero_iff.mpr hx)
  have he : (⟪modulus x,(model A).C t (modulus x)⟫_ℂ).re ≤
      ground (model A) t * ‖modulus x‖^2 := by
    rw [modulus_norm]
    exact (VolumeMin.diamagnetic δ η hbar t t x).trans h
  have hg := VolumeMin.minimizing_eigen (model A) t hn he
  rw [model_C,C_split,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    Complex.coe_smul] at hg
  exact hg

theorem full_min (hN : 3 ≤ N) (hm : 3 ≤ m) (hη : η ≠ 0) (hh : hbar ≠ 0)
    {a b : ℝ} (hab : a ≠ b) {x : Space N m}
    (ha : (⟪x,C A a x⟫_ℂ).re ≤ ground (model A) a * ‖x‖^2)
    (hb : (⟪x,C A b x⟫_ℂ).re ≤ ground (model A) b * ‖x‖^2) : x = 0 := by
  by_contra hx
  have he : (Real.exp a)^2 ≠ (Real.exp b)^2 := by
    rw [sq,sq,← Real.exp_add,← Real.exp_add]
    exact fun e => hab (by linarith only [Real.exp_injective e])
  obtain ⟨ht,q,hq⟩ := two_equations (T_sa A) (T_uniform N m δ η hbar)
    (VolumeMin.uniform_positive hx).ne' he (modulus_ground hx ha) (modulus_ground hx hb)
  have hz := kinetic_potential hN hm hη hh ht hq
  exact hx (norm_eq_zero.mp ((modulus_norm x).symm.trans (norm_eq_zero.mpr hz)))

#print axioms two_equations
#print axioms modulus_ground
#print axioms full_min
end ADM.Gowdy.VolumeTwoMin

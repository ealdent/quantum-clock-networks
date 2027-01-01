import SplitAxialKernelPair

/-! # Exact periodicity of the null profiles on every grid size -/
noncomputable section
namespace ADM.Split.AxialLie
open SplitLimit TorusSpace Finset SplitADM Repeat
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

open Dispersion (Axial)
open NodeShift (spatial)
open Three.BetaTest (movedSite)
variable {n : ℕ} {z : Raw n} {u v : R} {c : ℝ}

/-- One longitudinal lattice step. -/
def axisUnit (n : ℕ) : Cell n := rot n (arm 0 r1 n)

private theorem axisUnit_zero (n : ℕ) : axisUnit n 0 = 1 := by
  simp [axisUnit, rot, arm, r1, Radius.fixed]

private theorem eight_axis (n : ℕ) : rot n (eight.steps n) = (8 : ℕ) • axisUnit n := by
  funext i
  by_cases h : i = 0 <;>
    simp [axisUnit, rot, arm, r1, Radius.fixed, eight, Near.fixed, h, Ne.symm, nsmul_eq_mul]

private theorem opposite_iff (U : Cell n → ℝ) (e : Cell n) :
    (∀ x, U (x + -e) = U (x + e)) ↔ Function.Periodic U ((2 : ℕ) • e) := by
  constructor
  · intro h x
    simpa only [two_nsmul, ← add_assoc, add_neg_cancel_right] using (h (x + e)).symm
  · intro h x
    simpa only [two_nsmul, ← add_assoc, neg_add_cancel_right] using (h (x + -e)).symm

theorem skewEight_zero_iff (U : Cell n → ℝ) :
    skewEight U = 0 ↔ Function.Periodic U ((16 : ℕ) • axisUnit n) := by
  have h : (16 : ℕ) • axisUnit n = (2 : ℕ) • rot n (eight.steps n) := by
    rw [eight_axis, smul_smul]
    rfl
  rw [h, ← opposite_iff, funext_iff]
  simp only [skewEight, SplitLimit.shift, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.sub_apply, Pi.zero_apply, sub_eq_zero, rot_neg]

theorem diff_zero_iff (U : Cell n → ℝ) :
    gridDiff n 0 r1 U = 0 ↔ Function.Periodic U ((2 : ℕ) • axisUnit n) := by
  rw [← opposite_iff, funext_iff]
  apply forall_congr'
  intro x
  change FlatPair.difference r1 0 U x = 0 ↔ _
  have h : (2 * r1.h n)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero (r1.h_pos n).ne')
  rw [FlatPair.difference, rot_neg, mul_eq_zero, or_iff_right h, sub_eq_zero, eq_comm]
  rfl

theorem mean_self_zero (U : Cell n → ℝ) : mean n (U * U) = 0 ↔ U = 0 := by
  constructor
  · intro h
    rw [mean_eq, mul_eq_zero, or_iff_right (inv_ne_zero (count_pos n).ne')] at h
    have hn (x : Cell n) (_ : x ∈ univ) : 0 ≤ (U * U) x := mul_self_nonneg _
    funext x
    exact mul_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hn).mp h x (mem_univ x))
  · rintro rfl
    rw [zero_mul, map_zero]

/-- A skew difference in the kernel of the centered derivative must vanish.
Its period two entails period sixteen, so it is in the kernel of the same
skew difference whose range contains it. -/
theorem skewEight_diff_zero (U : Cell n → ℝ) :
    gridDiff n 0 r1 (skewEight U) = 0 ↔ skewEight U = 0 := by
  constructor
  · intro h
    have hp := ((diff_zero_iff _).mp h).nsmul 8
    rw [smul_smul] at hp
    have hk := (skewEight_zero_iff _).mpr hp
    apply (mean_self_zero _).mp
    rw [skewEight_parts, hk, zero_mul, map_zero, neg_zero]
  · intro h
    rw [h, map_zero]

private theorem halve_period (hN : Odd (n+1)) {U : Cell n → ℝ} {e : Cell n}
    (h : Function.Periodic U ((2 : ℕ) • e)) : Function.Periodic U e := by
  obtain ⟨m, hm⟩ := hN
  have he : (n+1) • e = 0 := by
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rfl
  have hp := h.nsmul (m+1)
  rw [smul_smul, show (m+1)*2 = n+1+1 by omega, succ_nsmul, he, zero_add] at hp
  exact hp

theorem skewEight_constant_iff (hN : Odd (n+1)) {U : Cell n → ℝ} (hU : Axial U) :
    skewEight U = 0 ↔ ∀ x y, U x = U y := by
  rw [skewEight_zero_iff]
  constructor
  · intro h
    have hp : Function.Periodic U (axisUnit n) := by
      apply halve_period hN
      apply halve_period hN
      apply halve_period hN
      apply halve_period hN
      simpa only [smul_smul] using h
    have h0 (x : Cell n) : U x = U 0 := by
      refine (hU x ((x 0).val • axisUnit n) ?_).trans (hp.nsmul_eq _)
      rw [Pi.smul_apply, axisUnit_zero, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    intro x y
    exact (h0 x).trans (h0 y).symm
  · exact fun h x => h _ _

#print axioms axisUnit
#print axioms skewEight_zero_iff
#print axioms diff_zero_iff
#print axioms mean_self_zero
#print axioms skewEight_diff_zero
#print axioms skewEight_constant_iff

end ADM.Split.AxialLie

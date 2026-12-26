import ClockFlow.ShortFilter

/-! A measured contrast certifies a chain already in the response
space. The number of moment readings is the product of lag and rounds. -/
noncomputable section
namespace ClockFlow.Arrow
open Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] E} {a b x y : E} {i j k : ℤ}

open Real
variable {L R : ℕ} {δ ε : ℝ}

def approximate (U : E ≃ₗᵢ[ℝ] E) (L : ℕ) (δ : ℝ) (x : E) :=
  ‖x‖ = 1 ∧ ∀ i j : Fin (L+1), i ≠ j →
    |inner ℝ (tick U i.val x) (tick U j.val x)| ≤ δ

theorem good.normalize (g : good U L δ x) (p : x ≠ 0) :
    approximate U L δ (‖x‖⁻¹ • x) := by
  let y := ‖x‖⁻¹ • x
  have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr p
  have m {i j : Fin (L+1)} (s : i < j) :
      |inner ℝ (tick U i.val y) (tick U j.val y)| ≤ δ := by
    rw [relative]
    have u : tick U ((j.val:ℤ)-i.val) y =
        ‖x‖⁻¹ • tick U ((j.val:ℤ)-i.val) x := by rw [tick,tick]; exact map_smul _ _ _
    rw [u,show y=‖x‖⁻¹ • x from rfl,real_inner_smul_left,real_inner_smul_right,← mul_assoc,
      ← sq,inv_pow,abs_mul,abs_of_nonneg (by positivity),inv_mul_le_iff₀ (sq_pos_of_ne_zero h),
      mul_comm _ δ]
    exact g _ (by omega) (by omega)
  refine ⟨?_,fun i j n => ?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ h]
  rcases lt_or_gt_of_ne n with u|u
  · exact m u
  rw [real_inner_comm]
  exact m u

namespace Polar
variable (P : Polar E)

theorem extracted (u : ‖a‖ ≤ 1) (v : ‖b‖ ≤ 1) (p : 0 ≤ δ) (d : δ ≤ 1) (e : 0 ≤ ε)
    (h : ∀ j : ℕ, j < L*R → |P.probe a b j| ≤ ε)
    (s : (√(1-δ^2))^R + funded ε δ R < |P.probe a b (-1)|) :
    ∃ x ∈ accessible P.U a (L*R), approximate P.U L δ x ∧
      |P.probe a b (-1)| ≤ |P.probe x b (-1)| + funded ε δ R := by
  have k : hidden P.U a (P.listen b) (L*R) ε := by
    intro j w m
    rw [P.raw,show j-1=↑(j-1).toNat by omega]
    exact h _ (by omega)
  have w : ‖P.listen b‖ * ‖a‖ ≤ 1 :=
    (mul_le_of_le_one_left (norm_nonneg _) ((P.listen_norm b).trans v)).trans u
  have m : ∀ y, inner ℝ (P.listen b) y = P.probe y b (-1) := by
    intro y
    simpa only [origin,zero_sub] using P.raw y b 0
  obtain ⟨x,i,g,n,r⟩ := extract p d e k (by
    rw [m]
    exact lt_of_le_of_lt (add_le_add_right
      (mul_le_of_le_one_left (by positivity) w) _) s)
  rw [m,m] at r
  have l : x ≠ 0 := by
    intro f
    rw [← m x,f,inner_zero_right,abs_zero] at r
    linarith [pow_nonneg (sqrt_nonneg (1-δ^2)) R]
  refine ⟨_,(accessible P.U a _).smul_mem (‖x‖⁻¹) i,g.normalize l,r.trans ?_⟩
  apply add_le_add_right
  rw [← m,← m,real_inner_smul_right,abs_mul,abs_inv,abs_of_nonneg (norm_nonneg _)]
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_inv₀ (norm_pos_iff.mpr l) |>.mpr (n.trans u))

end Polar
end ClockFlow.Arrow

import GowdyVolumeSplitMin
import GowdyVolumeSeamMoving

/-! # Stability of the extensive minimum under changes to two links

A uniform bound on the difference of two quadratic forms transfers to
their attained minima. The estimate uses only the changed links. -/
noncomputable section
namespace ADM.Gowdy.VolumeRejoin
open VolumeRotor VolumeProp VolumeSeam
open VolumeSubtract (ground ground_cont ground_lower ground_vector)
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

section Comparison
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [FiniteDimensional ℂ E] [Nontrivial E]

theorem min_dist (A : Model E) (b : ℝ) (n : ℕ) (B : E →L[ℂ] E) {g K : ℝ}
    (hl : ∀ z, ‖z‖ = 1 → g ≤ (⟪z,B z⟫_ℂ).re)
    (he : ∃ z, ‖z‖ = 1 ∧ (⟪z,B z⟫_ℂ).re = g)
    (hd : ‖B - (n:ℝ)⁻¹ • A.C b‖ ≤ K) :
    |ground A b / (n:ℝ) - g| ≤ K := by
  have h (z : E) (hz : ‖z‖ = 1) :
      |(⟪z,B z⟫_ℂ).re - (⟪z,A.C b z⟫_ℂ).re / (n:ℝ)| ≤ K := by
    have hi := (Complex.abs_re_le_norm _).trans ((inner_bound _ hz).trans hd)
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,inner_sub_right,
      ← Complex.coe_smul,inner_smul_right,Complex.sub_re,Complex.re_ofReal_mul] at hi
    rw [div_eq_inv_mul]
    exact hi
  apply abs_sub_le_iff.mpr
  constructor
  · obtain ⟨y,hy,ey⟩ := he
    have hy' := (abs_sub_le_iff.mp (h y hy)).2
    rw [ey] at hy'
    have hg := ground_lower A b y
    rw [hy,one_pow,mul_one] at hg
    exact le_trans (sub_le_sub_right (div_le_div_of_nonneg_right hg (by positivity)) _) hy'
  · obtain ⟨x,hx,ex⟩ := ground_vector A b
    have hx' := (abs_sub_le_iff.mp (h x hx)).1
    have heq : (⟪x,A.C b x⟫_ℂ).re = ground A b := by
      rw [ex,inner_smul_right,inner_self_eq_norm_sq_to_K,hx]
      simp
    rw [heq] at hx'
    exact (sub_le_sub_right (hl x hx) _).trans hx'
end Comparison

variable {n m : ℕ} [NeZero n] [NeZero m] (δ η hbar : ℝ)
  {p : ZMod n → ZMod n} {b h : ℝ}
local notation "G" => generators n m δ η hbar
local notation "A" => lattice n m δ η hbar

theorem cost (hp : Few p) (hb : b ≤ h) :
    ‖total G p b - (n:ℝ)⁻¹ • (VolumeGraph.model A).C b‖ ≤ changeCost m δ η hbar h :=
  (changed (m := m) (δ := δ) (η := η) (hbar := hbar) hp hb 0 0 le_rfl
    (fun _ => by simp [VolumeInfluence.comm])).norm

theorem movingCost (hp : Few p) (hb : b ≤ h) :
    ‖movingTotal G p b - (n:ℝ)⁻¹ • (VolumeMoving.model A).C b‖ ≤ movingChangeCost m δ η hbar h :=
  (movingChanged (m := m) (δ := δ) (η := η) (hbar := hbar) hp hb 0 0 le_rfl
    (fun _ => by simp [VolumeInfluence.comm])).norm

#print axioms min_dist
#print axioms cost
#print axioms movingCost
end ADM.Gowdy.VolumeRejoin

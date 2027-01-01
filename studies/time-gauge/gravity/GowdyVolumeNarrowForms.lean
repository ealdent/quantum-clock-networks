import GowdyVolumeNarrowPotential
import GowdyVolumeAccelBase

/-! # Kinetic and spatial forms of the normalized cyclic vector -/
noncomputable section
namespace ADM.Gowdy.VolumeNarrow
open VolumeRotor
open VolumeTrial (product product_support)
open VolumeGraph (fixed spacing spacing_pos spacing_cover diff square square_inner)
open VolumeMoving (physical physicalT physicalV)
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1250000
set_option maxRecDepth 3400
open VolumeAccel (mean mean_smul)

section Forms
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {N : ℕ} [NeZero N]

private theorem pair_bound (F G : ZMod N → E →L[ℂ] E) {x : E} {a b : ℝ}
    (hx : x ≠ 0)
    (hf : ∀ i, ‖F i x‖ ≤ a * (‖x‖ / spacing N))
    (hg : ∀ i, ‖G i x‖ ≤ b * (‖x‖ / spacing N)) :
    mean ((2*Real.pi*spacing N) • ∑ i, (square (F i) + square (G i))) (unitVector x) ≤
      (a^2 + b^2) * (N:ℝ)^2 := by
  have hs := spacing_pos N
  have hh (i : ZMod N) : (⟪x,(square (F i) + square (G i)) x⟫_ℂ).re ≤
      (a^2 + b^2) * (‖x‖/spacing N)^2 := by
    rw [ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re,square_inner,square_inner]
    refine (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hf i) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hg i) 2)).trans_eq ?_
    rw [mul_pow,mul_pow,add_mul]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (norm_pos_iff.mpr hx))
  have hn : ‖(‖x‖ : ℂ)‖ = ‖x‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  rw [← show ‖(‖x‖ : ℂ)‖^2 = ‖x‖^2 by rw [hn],← mean_smul,unitVector_smul,mean,
    ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_right,Complex.re_ofReal_mul,
    ContinuousLinearMap.sum_apply,inner_sum,Complex.re_sum,hn]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => hh i)) (by positivity)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
  have hc := spacing_cover N
  rw [ZMod.card] at hc
  rw [← hc]
  field_simp

end Forms

variable {N m : ℕ} [NeZero N] [NeZero m] {δ η R : ℝ} (hbar : ℝ)
local notation "A" => lattice N m δ η hbar
local notation "X" => product N m (R*δ) (R*η)
local notation "v" => state N m δ η hbar R

def kineticCost (H : ℝ) := (3*|H|)^2 + (Real.exp 2*(3*|H|))^2

theorem kinetic_bound (hR : 1 ≤ R) (hδ : 0 < δ) (hη : 0 < η) :
    (⟪v,physicalT A v⟫_ℂ).re ≤ kineticCost (R*hbar) * (N:ℝ)^2 := by
  change (⟪(v).val,(physicalT A v : Space N m)⟫_ℂ).re ≤ _
  rw [VolumeMoving.physicalT_apply]
  apply pair_bound (A).p (fun i => (A).down i * (A).M i) (VolumeTrial.product_ne N m (R*δ) (R*η))
  · exact p_bound hbar (zero_lt_one.trans_le hR) hδ
  intro i
  rw [ContinuousLinearMap.mul_apply,mul_assoc (Real.exp 2)]
  exact down_M_bound hbar hR hη i

theorem potential_bound (hR : 1 ≤ R) :
    (⟪v,physicalV A v⟫_ℂ).re ≤ VolumeTrial.cost 0 0 / R^2 * (N:ℝ)^2 := by
  change (⟪(v).val,(physicalV A v : Space N m)⟫_ℂ).re ≤ _
  rw [VolumeMoving.physicalV_apply]
  have hr := zero_lt_one.trans_le hR
  have h := pair_bound (diff (A).q) (fun i => (A).up i * diff (A).ψ i)
    (a := 4/R) (b := Real.exp 2 * (4/R))
    (VolumeTrial.product_ne N m (R*δ) (R*η)) (q_bound hbar hr)
    (fun i => by rw [ContinuousLinearMap.mul_apply,mul_assoc (Real.exp 2)]
                 exact up_psi_bound hbar hR i)
  refine h.trans_eq ?_
  rw [VolumeTrial.cost,Real.exp_zero,abs_zero]
  ring

#print axioms kineticCost
#print axioms kinetic_bound
#print axioms potential_bound
end ADM.Gowdy.VolumeNarrow

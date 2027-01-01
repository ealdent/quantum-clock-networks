import GowdyVolumeSeamDiff

/-! # Stability of extensive expectations

Transport the unperturbed observable to any intermediate time. A
uniform bound on the commutators with the generators then controls
the derivative of its expectation in the rewired evolution. This uses
an upper bound on time, with no ordering requirement on the endpoints.
-/
noncomputable section
namespace ADM.Gowdy.VolumeSeam
open VolumeGraph (P C model)
open VolumeRotor (Space SiteOp lattice)
open VolumeProp
open VolumeInfluence (comm Rate pull)
open VolumeSites (Control)
open scoped InnerProductSpace
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3400
set_option maxRecDepth 3200

open Set
open scoped ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {u : ℝ → E} {v : E} {M : Model E} {t s k h : ℝ}

theorem conservation (Y : ℝ → E →L[ℂ] E) (hY : ∀ r, IsSelfAdjoint (Y r))
    (hv : ‖v‖ = 1) (h₀ : u 0 = v)
    (hu : ∀ r, HasDerivAt u ((-Complex.I) • Y r (u r)) r) (r : ℝ) : ‖u r‖ = 1 := by
  have hd (s : ℝ) : HasDerivAt (fun a => ⟪u a,u a⟫_ℂ) 0 s := by
    have he : ⟪Y s (u s),u s⟫_ℂ = ⟪u s,Y s (u s)⟫_ℂ := (hY s).isSymmetric _ _
    have hh := (hu s).inner ℂ (hu s)
    rw [inner_smul_right,inner_smul_left,map_neg,Complex.conj_I,neg_neg,he,neg_mul,
      neg_add_cancel] at hh
    exact hh
  have he := is_const_of_deriv_eq_zero (fun a => (hd a).differentiableAt)
    (fun a => (hd a).deriv) r 0
  have hq := congrArg (fun z : ℂ => RCLike.re z) he
  change RCLike.re ⟪u r,u r⟫_ℂ = RCLike.re ⟪u 0,u 0⟫_ℂ at hq
  rw [h₀,inner_self_eq_norm_sq,inner_self_eq_norm_sq,hv] at hq
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hq

variable {ι : Type} [Fintype ι] [Nonempty ι]
variable {B L D : ℝ} {G : ι → E →L[ℂ] E}

theorem influence (M : Model E) (k : ℝ) (ht : |t| ≤ h) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hR : ∀ r, r ≤ h → Rate G (ham M k r) L)
    (hC : ∀ i, ‖comm (G i) (k⁻¹ • M.C t)‖ ≤ B) (r : ℝ) (hr : r ∈ uIcc 0 t) (i : ι) :
    ‖comm (G i) (pull M k r t (k⁻¹ • M.C t))‖ ≤ B * Real.exp (L*h) := by
  have he : ∀ a ∈ uIcc 0 t, a ≤ h := fun a ha =>
    ha.2.trans (max_le ((abs_nonneg _).trans ht) ((le_abs_self _).trans ht))
  have hd := abs_sub_right_of_mem_uIcc hr
  rw [sub_zero] at hd
  exact (VolumeInfluence.growth M k r t _ G
    (fun a ha => hR a (he a (uIcc_subset_uIcc_right hr ha))) hC i).trans
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hd.trans ht) hL)) hB)

def error (D B L h : ℝ) := D * (B * Real.exp (L*h)) * h + D

theorem stability (M : Model E) (k : ℝ) (J : ℝ → E →L[ℂ] E) (hJ : ∀ r, IsSelfAdjoint (J r))
    (hD : 0 ≤ D) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hR : ∀ r, r ≤ h → Rate G (ham M k r) L)
    (hC : ∀ i, ‖comm (G i) (k⁻¹ • M.C t)‖ ≤ B)
    (hJ' : ∀ r, r ≤ h → ∀ (Y : E →L[ℂ] E) (d : ℝ), 0 ≤ d →
      (∀ i, ‖comm (G i) Y‖ ≤ d) → Control Y d (J r - k⁻¹ • M.C r) D)
    (hv : ‖v‖ = 1) (h₀ : u 0 = v)
    (hu : ∀ r, HasDerivAt u ((-Complex.I) • ((M.P r + J r) (u r))) r) (ht : |t| ≤ h) :
    |(⟪U M k 0 t v,(k⁻¹ • M.C t) (U M k 0 t v)⟫_ℂ).re - (⟪u t,J t (u t)⟫_ℂ).re| ≤
      error D B L h := by
  let Y := fun r => M.P r + J r
  have hY (r) : IsSelfAdjoint (Y r) := (M.P_sa r).add (hJ r)
  have hn := conservation Y hY hv h₀ hu
  have hc (r : ℝ) (hr : r ∈ uIcc 0 t) :
      ‖comm (Y r - ham M k r) (pull M k r t (k⁻¹ • M.C t))‖ ≤ D * (B * Real.exp (L*h)) := by
    have hrh : r ≤ h :=
      hr.2.trans (max_le ((abs_nonneg _).trans ht) ((le_abs_self _).trans ht))
    rw [show Y r - ham M k r = J r - k⁻¹ • M.C r by
      dsimp only [Y,ham]
      abel]
    exact (hJ' r hrh _ _ (by positivity) (influence M k ht hB hL hR hC r hr)).error
  have hp := perturbation M k t _ Y hY h₀ hn hu hc
  have hq := (hJ' t ((le_abs_self _).trans ht) 0 0 le_rfl
    (by simp [VolumeInfluence.comm])).norm
  have he := (inner_bound _ (hn t)).trans hq
  rw [ContinuousLinearMap.sub_apply,inner_sub_right,norm_sub_rev] at he
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (hp.trans (mul_le_mul_of_nonneg_left ht (by positivity))) he)


#print axioms conservation
#print axioms influence
#print axioms error
#print axioms stability
end ADM.Gowdy.VolumeSeam

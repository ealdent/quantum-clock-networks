import GowdyVolumeRotorEntangle
import GowdyVolumeRotorBounds

/-! # A linear lower bound on distance to every product

The same constant works for all local phases and product approximants,
including approximants chosen after the time and the phase. On the
reciprocal domain the bound uses the transverse norms of reciprocal
scale and interaction, each relative to the initial factor.
-/
noncomputable section
namespace ADM.Gowdy.VolumeRotor
open History MeasureTheory Filter ArealFourier VolumeProp
open scoped InnerProductSpace Topology
set_option maxHeartbeats 1100000
set_option maxRecDepth 2900

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem transverse_norm {x : E} (hx : x ≠ 0) (y : E) :
    ‖⟪reject x y,y⟫_ℂ‖ = ‖reject x y‖^2 := by
  rw [reject_inner hx,inner_self_eq_norm_sq_to_K,norm_pow]
  simp

variable [CompleteSpace E] (B : Model E) {f g : Weyl.H} {x : E}

theorem reciprocal_gap (a : ℝ) (hfg : Reciprocal f g) (hf : f ≠ 0) (hx : x ≠ 0)
    (hC : ∀ z : ℂ, B.C a x ≠ z • x) :
    ∀ᶠ t in 𝓝[≠] a, ∀ X Y : Kin E, Product Y →
      (∀ᵐ k : ℝ ∂volume, ∃ z : ℂ, ‖z‖ ≤ 1 ∧
        ((dynamics B).U a t (tensor f x)) k = z • X k) →
      (‖reject f g‖ * ‖reject x (B.C a x)‖ / 8) * |t-a| ≤ ‖X - Y‖ := by
  let r := reject f g
  let w := reject x (B.C a x)
  have hd := minor_derivative B a hfg hf hx
  have h₀ : minor f r x w ((dynamics B).U a a (tensor f x)) = 0 := by
    rw [(dynamics B).self]
    exact (tensor_product f x).minor_zero _ _ _ _
  have hn := initial_lower hd h₀
    (mul_ne_zero (mul_ne_zero (inner_self_ne_zero.mpr hf) (inner_self_ne_zero.mpr hx))
      (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
        (mul_ne_zero (reject_detect hf (hfg.independent hf)) (reject_detect hx hC))))
  have hr : 0 < ‖r‖ := norm_pos_iff.mpr (reject_ne (hfg.independent hf))
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr (reject_ne hC)
  have hf' := norm_pos_iff.mpr hf
  have hx' := norm_pos_iff.mpr hx
  filter_upwards [hn] with t ht X Y hY he
  have h := ht.trans (minor_filtered f r x w hY he)
  rw [norm_mul,norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,norm_mul,
    transverse_norm hf,transverse_norm hx,inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K,norm_pow,norm_pow,LinearIsometryEquiv.norm_map,tensor_norm] at h
  simp only [RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at h
  apply (mul_le_mul_iff_right₀ (show 0 < 4 * ‖f‖ * ‖r‖ * ‖x‖ * ‖w‖ * (‖f‖ * ‖x‖) by
    positivity)).mp
  exact le_trans (le_of_eq (by dsimp only [r,w]; ring)) h

theorem mask_bound (k : ℝ) : ‖(mask k : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,mask,abs_div,
    abs_of_pos (show (0:ℝ) < 1 + |k| by positivity)]
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left zero_le_one)

def Gap (B : Model E) (a : ℝ) (f : Weyl.H) (x : E) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝[≠] a, ∀ X Y : Kin E, Product Y →
    (∀ᵐ k : ℝ ∂volume, ∃ z : ℂ, ‖z‖ = 1 ∧ X k = z • ((dynamics B).U a t (tensor f x)) k) →
    c * |t-a| ≤ ‖X - Y‖

theorem entanglement_gap (a : ℝ) (hf : f ≠ 0) (hx : x ≠ 0)
    (hC : ∀ z : ℂ, B.C a x ≠ z • x) : Gap B a f x := by
  obtain ⟨F,g,hF,hfg,h⟩ := regularize hf
  refine ⟨‖reject F g‖ * ‖reject x (B.C a x)‖ / 8,?_,?_⟩
  · exact div_pos (mul_pos (norm_pos_iff.mpr (reject_ne (hfg.independent hF)))
      (norm_pos_iff.mpr (reject_ne hC))) (by norm_num)
  filter_upwards [reciprocal_gap B a hfg hF hx hC] with t ht X Y hY he
  apply ht X Y hY
  filter_upwards [scale_change B a t x h,he] with k hk hX
  obtain ⟨z,hn,hz⟩ := hX
  refine ⟨(mask k : ℂ) * z⁻¹,?_,?_⟩
  · rw [norm_mul,norm_inv,hn,inv_one,mul_one]
    exact mask_bound k
  · have hn' : z ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
    rw [hz,← smul_smul,inv_smul_smul₀ hn',hk]


#print axioms transverse_norm
#print axioms reciprocal_gap
#print axioms mask_bound
#print axioms Gap
#print axioms entanglement_gap
end ADM.Gowdy.VolumeRotor

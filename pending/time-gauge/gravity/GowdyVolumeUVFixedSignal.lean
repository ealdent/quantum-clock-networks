import GowdyVolumeUVInvert

/-! # Recovering reciprocal momentum from a detector with arbitrary nonzero gain -/

noncomputable section
namespace ADM.Gowdy.VolumeUV.Rigidity

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
open Weyl (phase phase_norm)

/-- Equality of weak interference responses for a fixed detector gain. -/
def Reads (T : State →L[ℂ] State) (p g : ℝ) : Prop :=
  ∀ x y : State,
    (∫ k : ℝ, (1 + ((g:ℂ)/2)^2 * (1 - phase (p/k)))⁻¹ * ⟪x k,T y k⟫_ℂ) =
      ∫ k : ℝ, (1 + ((g:ℂ)/2)^2 * (1 - phase (p/k)))⁻¹ *
        ⟪ContinuousLinearMap.adjoint T x k,y k⟫_ℂ

/-- The denominator has real part at least one. Testing against its two
multiplication operators therefore recovers the signal at every nonzero gain. -/
theorem Reads.signal_eq {T : State →L[ℂ] State} {p g : ℝ}
    (h : Reads T p g) (hg : g ≠ 0) (y : State) :
    T (signal p y) = signal p (T y) := by
  let c : ℂ := (((g/2)^2 : ℝ) : ℂ)
  have hc : ((g:ℂ)/2)^2 = c := by
    simp only [c,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_ofNat]
  have hc0 : c ≠ 0 := by
    rw [← hc]
    exact pow_ne_zero _ (div_ne_zero (Complex.ofReal_ne_zero.mpr hg) (by norm_num))
  let d (q k : ℝ) := 1 + c * (1 - phase (q/k))
  let D (q : ℝ) (v : State) := v + c • (v - signal q v)
  have hne (k : ℝ) : d p k ≠ 0 := by
    apply Complex.ne_zero_of_re_pos
    have hle := Complex.re_le_norm (phase (p/k))
    rw [phase_norm] at hle
    simp only [d,c,Complex.add_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re]
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hle))
  have hconj (k : ℝ) : conj (d (-p) k) = d p k := by
    have he := divisor_conj p k
    rw [map_sub,map_ofNat] at he
    simp only [d,c,map_add,map_sub,map_mul,map_one,Complex.conj_ofReal,sub_right_inj.mp he]
  have hD (q : ℝ) (v : State) : ∀ᵐ k : ℝ, D q v k = d q k • v k := by
    filter_upwards [signal_ae q v,Lp.coeFn_add v (c • (v - signal q v)),
      Lp.coeFn_smul c (v - signal q v),Lp.coeFn_sub v (signal q v)] with k hs ha hm hd
    simp only [D,d,ha,hm,hd,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,hs,
      add_smul,one_smul,mul_smul,sub_smul]
  have flip (v w : State) : ⟪D (-p) v,w⟫_ℂ = ⟪v,D p w⟫_ℂ := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hD (-p) v,hD p w] with k h₁ h₂
    rw [h₁,h₂,inner_smul_left,inner_smul_right,hconj]
  have left (v w : State) :
      (∫ k : ℝ, (d p k)⁻¹ * ⟪D (-p) v k,w k⟫_ℂ) = ⟪v,w⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hD (-p) v] with k hv
    rw [hv,inner_smul_left,hconj,inv_mul_cancel_left₀ (hne k)]
  have right (v w : State) :
      (∫ k : ℝ, (d p k)⁻¹ * ⟪v k,D p w k⟫_ℂ) = ⟪v,w⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hD p w] with k hw
    rw [hw,inner_smul_right,inv_mul_cancel_left₀ (hne k)]
  have he : T (D p y) = D p (T y) := by
    apply ext_inner_left ℂ
    intro x
    have hv := h (D (-p) x) (D p y)
    simp only [hc] at hv
    change (∫ k : ℝ, (d p k)⁻¹ * ⟪D (-p) x k,T (D p y) k⟫_ℂ) =
      ∫ k : ℝ, (d p k)⁻¹ * ⟪ContinuousLinearMap.adjoint T (D (-p) x) k,D p y k⟫_ℂ at hv
    rw [left,right,ContinuousLinearMap.adjoint_inner_left,flip] at hv
    exact hv
  simp only [D,map_add,map_sub,map_smul] at he
  exact sub_right_inj.mp (smul_right_injective State hc0 (add_left_cancel he))

#print axioms Reads
#print axioms Reads.signal_eq

end ADM.Gowdy.VolumeUV.Rigidity

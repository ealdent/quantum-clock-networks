import SliceHarmonicControl

/-! # Harmonic measure forces a mean-energy cost throughout an arbitrary return band -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Confidence.Harmonic
open Complex
variable {a b L E C τ : ℝ} {z : ℂ} {F : ℂ → ℂ}
  (hW : ∀ ⦃w : ℂ⦄, 0 ≤ w.re → Regular a b w → (W a b w).re ≤ 1)
  (h0 : ∀ ⦃t : ℝ⦄, |t| < a ∨ b < |t| → (W a b (t*I)).re = 0)

include hW h0

theorem weighted (hL : 0 ≤ L)
    (hd : DiffContOnCl ℂ F {w | 0 < w.re})
    (hb : ∀ ⦃w : ℂ⦄, 0 ≤ w.re → ‖F w‖ ≤ 1)
    (hm : ∀ x : ℝ, 0 < x → Real.exp (-(x*E)) ≤ ‖F x‖)
    (ht : ∀ t : ℝ, a < |t| → |t| < b → ‖F (t*I)‖ ≤ Real.exp (-L))
    (x : ℝ) (hx : 0 < x) : L * (W a b x).re ≤ x*E := by
  have hp : 0 < (x:ℂ).re := hx
  have hs := ((cut_limit (regular_of_pos a b hp)).norm.mul_const
    (Real.exp (L*((W a b x).re-1)))).mul_const ‖F x‖
  have hc := le_of_tendsto hs (show ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ‖cut τ a b x‖ * Real.exp (L*((W a b x).re-1)) * ‖F x‖ ≤ Real.exp (-L) from
      by
        filter_upwards [self_mem_nhdsWithin] with τ hτ
        exact controlled hW h0 hτ hL hd hb ht hp.le)
  rw [norm_one,one_mul] at hc
  have hh := (mul_le_mul_of_nonneg_left (hm x hx) (Real.exp_pos _).le).trans hc
  rw [← Real.exp_add,Real.exp_le_exp] at hh
  linarith

theorem slope_bound {r : ℝ} (hw : W a b 0 = 0)
    (hs : HasDerivAt (fun x : ℝ => (W a b x).re) r 0) (hL : 0 ≤ L)
    (hd : DiffContOnCl ℂ F {w | 0 < w.re})
    (hb : ∀ ⦃w : ℂ⦄, 0 ≤ w.re → ‖F w‖ ≤ 1)
    (hm : ∀ x : ℝ, 0 < x → Real.exp (-(x*E)) ≤ ‖F x‖)
    (ht : ∀ t : ℝ, a < |t| → |t| < b → ‖F (t*I)‖ ≤ Real.exp (-L)) :
    L * r ≤ E := by
  have h := (hs.const_mul L).tendsto_slope_zero_right
  refine le_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [zero_add,ofReal_zero,hw,zero_re,mul_zero,sub_zero,smul_eq_mul]
  exact (inv_mul_le_iff₀ (show (0:ℝ) < x from hx)).mpr (weighted hW h0 hL hd hb hm ht x hx)

#print axioms weighted
#print axioms slope_bound

end Confidence.Harmonic

end ADM.Slice

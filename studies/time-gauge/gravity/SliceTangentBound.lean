import SliceSparseOrbit
import SliceMean

/-! # Separation from a commutant along a curve -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open Pair
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U Z : ℝ → Op E} {V₀ Y : Op E} {t r e : ℝ} {x : X}

omit [CompleteSpace E] in
theorem tangent_le {B : Op E} (hd : HasDerivAt Z V₀ t)
    (hb : Commute B (Z t)) {c : ℝ} (hc : c < ‖B * V₀ - V₀ * B‖) :
    ∀ᶠ s in 𝓝[≠] t, ∀ K : Op E, Commute B K →
      c * |s-t| < (2*‖B‖) * ‖Z s - K‖ := by
  have hl := (hasDerivAt_iff_tendsto_slope.mp
    ((hd.const_mul B).fun_sub (hd.mul_const B))).norm
  filter_upwards [hl.eventually (lt_mem_nhds hc),self_mem_nhdsWithin] with s hs hn K hk
  change s ≠ t at hn
  rw [slope_def_module,sub_eq_zero.mpr hb.eq,sub_zero,norm_smul,Real.norm_eq_abs,abs_inv,
    lt_inv_mul_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hn)),mul_comm |s-t|] at hs
  refine hs.trans_le ?_
  rw [show B * Z s - Z s * B = B * (Z s - K) - (Z s - K) * B from by
    rw [mul_sub,sub_mul,hk.eq]; abel]
  exact (norm_sub_le _ _).trans (((add_le_add (norm_mul_le _ _) (norm_mul_le _ _))).trans_eq
    (by ring))

#print axioms tangent_le

end ADM.Slice

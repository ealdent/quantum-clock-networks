import SliceHarmonicCut

/-! # A bounded analytic barrier continuous at all four transition frequencies -/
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

def barrier (τ a b L : ℝ) (z : ℂ) : ℂ :=
  cut τ a b z * exp ((L:ℂ) * (W a b z - 1))

theorem barrier_norm (τ a b L : ℝ) (z : ℂ) :
    ‖barrier τ a b L z‖ = ‖cut τ a b z‖ * Real.exp (L*((W a b z).re-1)) := by
  rw [barrier,norm_mul,norm_exp,Complex.re_ofReal_mul,sub_re,one_re]

include hW

theorem barrier_le_cut (τ : ℝ) (hL : 0 ≤ L) (hz : 0 ≤ z.re) :
    ‖barrier τ a b L z‖ ≤ ‖cut τ a b z‖ := by
  rw [barrier_norm]
  by_cases hr : Regular a b z
  · exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hL (sub_nonpos.mpr (hW hz hr))))
  simp only [cut_zero τ hr,norm_zero,zero_mul,le_refl]

theorem barrier_regular (ht : 0 < τ) (hL : 0 ≤ L) :
    DiffContOnCl ℂ (barrier τ a b L) {z | 0 < z.re} where
  differentiableOn w hw := by
    have hp : 0 < w.re := hw
    exact ((cut_diff a b ht hp.le).mul
      (((W_diff a b hp).sub_const 1).const_mul (L:ℂ)).cexp).differentiableWithinAt
  continuousOn w hw := by
    have hp : ∀ᶠ z in 𝓝[closure {z : ℂ | 0 < z.re}] w, 0 ≤ z.re :=
      mem_of_superset self_mem_nhdsWithin
        (closure_minimal (s := {z : ℂ | 0 < z.re})
          (t := {z : ℂ | 0 ≤ z.re}) (fun z h => (show 0 < z.re from h).le)
          (isClosed_le continuous_const Complex.continuous_re))
    have hn : 0 ≤ w.re := hp.self_of_nhdsWithin hw
    have hc := (cut_diff a b ht hn).continuousAt
    by_cases hr : Regular a b w
    · exact (hc.mul (((W_cont hn hr).sub continuousAt_const).const_mul (L:ℂ)).cexp).continuousWithinAt
    rw [ContinuousWithinAt,show barrier τ a b L w = 0 by rw [barrier,cut_zero τ hr,zero_mul]]
    refine squeeze_zero_norm' (hp.mono fun _ hq => barrier_le_cut hW τ hL hq) ?_
    have hx := hc.norm.continuousWithinAt (s := closure {z : ℂ | 0 < z.re})
    rwa [ContinuousWithinAt,cut_zero τ hr,norm_zero] at hx

#print axioms barrier_norm
#print axioms barrier_le_cut
#print axioms barrier_regular

end Confidence.Harmonic

end ADM.Slice

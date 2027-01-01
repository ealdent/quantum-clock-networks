import SliceContinuousRealizationDirectBand

/-! # The simultaneous-null-set step for the frame with a moving label -/
noncomputable section
namespace ADM.Slice.ContinuousMeter
open Pair Filter Sample
open Sample.Binary (site)
open scoped Topology ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000
open MeasureTheory Shift Direct
namespace Realization
namespace Integral
variable {b : Bundle} {A : Surface} {S : Finset X} {N M : X → ℝ} {B C : X → X}

variable {U : Band b → Surface → Surface} {v : H} {p : C(Band b,ℝ)}

/-- The strong rank-one velocity assumption identifies the actual pointwise
velocity at the varying label index b r, outside a single null set. -/
theorem diagonal_ae (z : ↥(bundleCore b S).D) (hg : Good b.patch S A)
    (hu : ∀ ξ, Direction b.patch S (U ξ))
    (hc : ∀ T : ↥(domain b.patch S ℂ), Continuous
      (fun ξ => delta b.patch S (U ξ) T.val A))
    (hd : Along ((bundleCore b S).rep z).val A (fun ξ => U ξ A) p v) :
    ∀ᵐ r ∂(volume : Measure ℝ),
      delta b.patch S (U (index b r)) (z.val r).val A = (p (index b r) : ℂ) * v r := by
  let d (r : ℝ) (ξ : Band b) := delta b.patch S (U ξ) (z.val r).val A
  let g (r : ℝ) (ξ : Band b) := (p ξ : ℂ) * v r
  have hfixed (ξ : Band b) : ∀ᵐ r ∂(volume : Measure ℝ), d r ξ = g r ξ := by
    have hw (r : ℝ) : HasDerivAt (fun t => (z.val r).val (line A (U ξ A) t)) (d r ξ) 0 := by
      rw [show d r ξ = vary (z.val r).val A (U ξ A) from delta_at hg _ _]
      exact (show Test b.patch S (z.val r).val from (z.val r).property).lineHas hg
        ((hu ξ).regular hg)
    have ha := derivative_ae (W:=fun r t => (z.val r).val (line A (U ξ A) t))
      (w:=fun r => d r ξ) (fun t => (bundleCore b S).rep_ae z _) (hd ξ) hw
    filter_upwards [ha,Lp.coeFn_smul (p ξ) v] with r hr he
    change d r ξ = (p ξ : ℂ) * v r
    rw [← hr,he,Pi.smul_apply,← Complex.coe_smul,smul_eq_mul]
  have hcommon := common_ae (f:=d) (g:=g) (fun r => hc (z.val r))
    (fun r => (Complex.continuous_ofReal.comp p.continuous).mul continuous_const) hfixed
  filter_upwards [hcommon] with r hr using congrFun hr (index b r)

#print axioms diagonal_ae
end Integral
end Realization
end ADM.Slice.ContinuousMeter

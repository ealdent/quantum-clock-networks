import GowdyHistoryAction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Passing a moving scalar derivative identity through a dense set of probes -/

namespace ADM.Gowdy.History.Dynamics
open scoped InnerProductSpace Topology
open MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Integrate first in time, extend the identity continuously in the probe,
then differentiate. No time regularity of `x` is assumed. -/
theorem test_pass (D : Dynamics E) (a : ℝ) (x z : ℝ → E) (hz : Continuous z)
    (S : Set E) (hs : Dense S)
    (hd : ∀ v ∈ S, ∀ b : ℝ, HasDerivAt (fun t => ⟪x t,D.U a t v⟫_ℂ)
      ⟪z b,D.U a b v⟫_ℂ b)
    (v : E) (b : ℝ) :
    HasDerivAt (fun t => ⟪x t,D.U a t v⟫_ℂ) ⟪z b,D.U a b v⟫_ℂ b := by
  let F (w : E) (t : ℝ) := ⟪z t,D.U a t w⟫_ℂ
  have hc : Continuous (Function.uncurry F) :=
    (hz.comp continuous_snd).inner
      (D.joint.comp (continuous_const.prodMk (continuous_snd.prodMk continuous_fst)))
  have hF (w : E) : Continuous (F w) := hc.comp (continuous_const.prodMk continuous_id)
  have he : (fun t => ⟪x t,D.U a t v⟫_ℂ) =
      (fun t => (∫ r in a..t, F v r) + ⟪x a,D.U a a v⟫_ℂ) := by
    funext t
    have hp : Set.EqOn (fun w => ∫ r in a..t, F w r)
        (fun w => ⟪x t,D.U a t w⟫_ℂ - ⟪x a,D.U a a w⟫_ℂ) S := by
      intro w hw
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd w hw r)
        ((hF w).intervalIntegrable a t)
    have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hc a t
    have hx (r : ℝ) : Continuous (fun w => ⟪x r,D.U a r w⟫_ℂ) :=
      continuous_const.inner (D.U a r).continuous
    exact (eq_sub_iff_add_eq.mp (hp.closure hi ((hx t).sub (hx a)) (hs v))).symm
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right ((hF v).intervalIntegrable a b)
    (hF v).stronglyMeasurable.stronglyMeasurableAtFilter (hF v).continuousAt).add_const _

#print axioms test_pass

end ADM.Gowdy.History.Dynamics

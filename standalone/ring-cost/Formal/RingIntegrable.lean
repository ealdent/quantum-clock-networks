import Formal.RingCap
import Formal.RingImplementation
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
Continuation payoffs are integrable automatically for finite reference
measures. Absolute values satisfy exactly the same additive bound by
shifting every reported angle by π. Each budget is affine in the
acting effect while the other sites are fixed.
-/
noncomputable section
namespace RingIntegrable
open RingObservation RingAffine RingGram RingTrace RingRun RingInstruments
open RingContinuum RingBorn RingForest RingCap RingImplementation
open RingCosine RingHaar MeasureTheory

universe u
variable {E K J : Type} [Fintype E] [DecidableEq E] [Nonempty E] [Fintype J]
    [Fintype K] {e : Basis E J K} {R : RingHaar.Ring E}
    {M : States E K} {x : E → ℝ}

omit [Nonempty E] [DecidableEq E] in
theorem flip (h : Run e R M x) : Run e R M (-x) := by
  induction h with
  | row v U =>
    let W : Report E := ⟨fun i => -(U.value i),by simp [U.unit]⟩
    have d (b : Finset E → ℂ) : -contribution R b U = contribution R b W := by
      funext i
      simp only [contribution,cosine,W,Pi.neg_apply,neg_mul,map_neg,Complex.neg_re,mul_neg,
        integral_neg,neg_div]
    rw [d]
    exact Run.row _ _
  | split ok same total _ ih =>
    rw [← Finset.sum_neg_distrib]
    exact Run.split ok same total ih

theorem abs_bound (h : Run e R M x) (i : E) : ‖x i‖ ≤ cap e M i := by
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨neg_le.mp (run_bound (flip h) i),run_bound h i⟩

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {a : E} {N : Ω → States E K} {y : Ω → E → ℝ}

omit [Nonempty E] in
theorem budget_integrable (e : Basis E J K) (same : ∀ᵐ w ∂μ, Change a M (N w))
    (density : Integrable (fun w => entries (N w a)) μ) (i : E) :
    Integrable (fun w => cap e (N w) i) μ := by
  have ok (s : Finset E) : Integrable (fun w => sector e (N w) s) μ := by
    obtain ⟨L,c,d⟩ := separate_at _ (sector_separate e s) M a
    let ofL : Entries K →ₗ[ℝ] Mat K := {
      toFun := Matrix.of
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    apply (((L.comp ofL).toContinuousLinearMap.integrable_comp density).add (integrable_const c)).congr
    exact same.mono fun w h => (d _ h).symm
  exact (integrable_finset_sum _ (fun s _ =>
    (((ok s).add (ok (s.erase i))).div_const 2).const_mul (rate i s))).div_const _

theorem continuation (same : ∀ᵐ w ∂μ, Change a M (N w))
    (density : Integrable (fun w => entries (N w a)) μ)
    (meas : AEStronglyMeasurable y μ) (child : ∀ᵐ w ∂μ, Run e R (N w) (y w)) :
    Integrable y μ := by
  apply integrable_pi_iff.mpr
  intro i
  apply (budget_integrable e same density i).mono'
    ((continuous_apply i).comp_aestronglyMeasurable meas)
  exact child.mono fun _ h => abs_bound h i

end RingIntegrable

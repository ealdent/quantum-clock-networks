import SliceWeakEnergy
import SliceSemibounded

/-! # Weakly moving readings with a missing energy are exceptional -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open MeasureTheory Pair
open scoped Real
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U Z : ℝ → Op E} {Y V : Op E} {t r a : ℝ}
  {x w : E}

variable {b : ℝ}

/-- A dense common set of differentiable input vectors suffices to
detect equality. The weak rate may fail to exist on a null set. -/
def Common (U : ℝ → Op E) (a b : ℝ) :=
  Dense {x | ∀ s ∈ Icc a b, DifferentiableAt ℝ (fun w => U w x) s}

theorem Orbit.fixed (ho : Orbit U Y Z) (hD : Common U a b)
    (hz : ∀ᵐ s ∂volume.restrict (Ioo a b), WeakRate Z 0 s)
    (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) : Z r = Z t := by
  let D := {x : E | ∀ s ∈ Icc a b, DifferentiableAt ℝ (fun w => U w x) s}
  have h (x y : E) (hx : x ∈ D) (hy : y ∈ D) :
      ⟪x,Z r y⟫_ℂ = ⟪x,Z t y⟫_ℂ := by
    let F := fun s => ⟪x,Z s y⟫_ℂ
    have hd (s : ℝ) (hs : s ∈ Icc a b) : DifferentiableAt ℝ F s := by
      have he : F = fun s => ⟪U s x,Y (U s y)⟫_ℂ := funext fun s => ho.form s x y
      rw [he]
      exact (hx s hs).inner ℂ ((Y.restrictScalars ℝ).differentiableAt.comp s (hy s hs))
    apply fixed_ae (f:=F) (v:=deriv F) (fun s hs => (hd s hs).hasDerivAt) _ hr ht
    filter_upwards [hz] with s hs
    simpa only [ContinuousLinearMap.zero_apply,inner_zero_right] using (hs x y).deriv
  apply ContinuousLinearMap.ext
  intro y
  change Dense D at hD
  refine closure_minimal (s:=D) (t:={z | Z r z = Z t z}) ?_
    (isClosed_eq (Z r).continuous (Z t).continuous) (hD y)
  intro w hw
  apply ext_inner_left ℂ
  intro x
  exact closure_minimal (s:=D) (t:={z | ⟪z,Z r w⟫_ℂ = ⟪z,Z t w⟫_ℂ}) (fun z hz => h z w hz hw)
    (isClosed_eq (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)) (hD x)

/-- A pointwise obstruction independent of any choice of domain or rate. -/
theorem Orbit.exceptional (ho : Orbit U Y Z) (G : Pair.Field E) (g : ℝ → X → Block E) :
    {s | Fits G g s (Z s) ∧ (∃ K : Hamiltonian E, K.At U s) ∧
      (∃ e, ¬ Attains U s e) ∧ ∃ W ≠ 0, WeakRate Z W s}.Countable := by
  apply (Fits.weak_exceptions G g Z).mono
  rintro s ⟨hs,⟨K,hK⟩,⟨e,he⟩,W,hn,hw⟩
  exact ⟨hs,W,hw,fun hc => he (ho.unrestricted hK hw hc hn e)⟩

#print axioms Orbit.fixed
#print axioms Orbit.exceptional

end ADM.Slice

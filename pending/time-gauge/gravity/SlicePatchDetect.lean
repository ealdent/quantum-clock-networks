import SlicePatchBase
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # Detecting commutation by all measurable spatial patches -/
noncomputable section
namespace ADM.Slice
open Filter Set MeasureTheory Pair
open scoped Topology Pointwise
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000
open scoped InnerProductSpace
open TopologicalSpace
attribute [local instance] cell_finite
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {F H : X → Op E} {a : X → ℝ} {t r e : ℝ} {A : Set ℝ}
  {G : Pair.Field E} {g : ℝ → X → Block E}

/-- Localizing all spatial means detects the equation on each fixed
input vector, irrespective of the dimension or separability of E. -/
theorem WeakDensity.ae_commute_on (h : WeakDensity cell F a) (B : Op E)
    (hB : ∀ s : Set X, MeasurableSet s → Commute (h.restrict s).mean B) (v : E) :
    ∀ᵐ x ∂cell, F x (B v) = B (F x v) := by
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (h.vector (B v))
    (B.integrable_comp (h.vector v)) ?_
  intro s hs _
  have he := DFunLike.congr_fun (hB s hs).eq v
  rw [WeakDensity.right,WeakDensity.left] at he
  exact he

omit [CompleteSpace E] in
/-- A single conull set for the uncountable family of tests. The dense
set is chosen in the time × input space, independently of position. -/
theorem GroupLaw.simultaneous [SeparableSpace E] (hu : GroupLaw U)
    (hc : ∀ (t : ℝ) (v : E), ∀ᵐ x ∂cell, F x (U t v) = U t (F x v)) :
    ∀ᵐ x ∂cell, ∀ t : ℝ, Commute (F x) (U t) := by
  let d := denseSeq (ℝ × E)
  have hall : ∀ᵐ x ∂cell, ∀ n, F x (U (d n).1 (d n).2) = U (d n).1 (F x (d n).2) :=
    ae_all_iff.mpr fun n => hc _ _
  filter_upwards [hall] with x hx
  have he : (fun p : ℝ × E => F x (U p.1 p.2)) =
      fun p : ℝ × E => U p.1 (F x p.2) :=
    (denseRange_denseSeq (ℝ × E)).equalizer ((F x).continuous.comp hu.joint)
      (hu.joint.comp (continuous_fst.prodMk ((F x).continuous.comp continuous_snd)))
      (funext hx)
  intro t
  change F x * U t = _
  ext v
  exact congrFun he (t,v)

namespace PatchAt

/-- Earlier measurements need not exist for the patch. A common local
representation on any positive outer measure of times suffices. -/
theorem stationary_test (hu : GroupLaw U) (hm : ¬ Attains U r e)
    (h : WeakDensity cell F a) (hs : ∀ᵐ x ∂cell, IsSelfAdjoint (F x))
    (hA : 0 < volume A) (hp : ∀ t ∈ A, PatchAt G g U F t) (t : ℝ) (v : E) :
    ∀ᵐ x ∂cell, F x (U t v) = U t (F x v) :=
  h.ae_commute_on _ (fun _ hS => fixed_mean hu hm h hs hA hp hS t) v

theorem stationary_density [SeparableSpace E] (hu : GroupLaw U) (hm : ¬ Attains U r e)
    (h : WeakDensity cell F a) (hs : ∀ᵐ x ∂cell, IsSelfAdjoint (F x))
    (hA : 0 < volume A) (hp : ∀ t ∈ A, PatchAt G g U F t) :
    ∀ᵐ x ∂cell, ∀ t : ℝ, Commute (F x) (U t) :=
  hu.simultaneous (stationary_test hu hm h hs hA hp)

#print axioms WeakDensity.ae_commute_on
#print axioms GroupLaw.simultaneous
#print axioms stationary_test
#print axioms stationary_density
end PatchAt
end ADM.Slice

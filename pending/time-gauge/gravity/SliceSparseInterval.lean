import SliceSparse
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Continuous derivatives eliminate the countable exceptional times -/
noncomputable section
namespace ADM.Slice.Sparse
open Filter Set MeasureTheory
open scoped Topology

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
variable {Y v : ℝ → A} {K : ℝ → ℝ} {U I : Set ℝ} {t a b : ℝ}

private theorem continuous_of_rate (hy : ∀ t ∈ I, HasDerivAt Y (v t) t) :
    ContinuousOn Y I :=
  fun t ht => (hy t ht).continuousAt.continuousWithinAt

/-- On any open interval with continuous velocity, one failure forces
uncountably many. This statement does not use a contact estimate. -/
theorem uncountable_of_failure (ho : IsOpen I)
    (hy : ∀ t ∈ I, HasDerivAt Y (v t) t) (hv : ContinuousOn v I)
    (ht : t ∈ I) (hn : ¬ Commute (Y t) (v t)) :
    ¬ {s ∈ I | ¬ Commute (Y s) (v s)}.Countable := by
  intro hc
  have he : (fun s => Y s * v s) =ᵐ[volume.restrict I] (fun s => v s * Y s) := by
    filter_upwards [ae_restrict_mem ho.measurableSet, hc.ae_notMem (volume.restrict I)]
      with s hs h
    exact of_not_not fun h' => h ⟨hs,h'⟩
  have hY := continuous_of_rate hy
  exact hn (Measure.eqOn_open_of_ae_eq he ho (hY.mul hv) (hv.mul hY) ht)

/-- It suffices that U contain almost all interior times. The estimate only
compares times within U. No cost function is integrated. -/
theorem on_conull (hI : I ⊆ closure (interior I))
    (hu : ∀ᵐ t ∂volume.restrict (interior I), t ∈ U)
    (hy : ∀ t ∈ I, HasDerivAt Y (v t) t) (hv : ContinuousOn v I)
    (he : ∀ t ∈ U, ∃ C : ℝ, ∀ᶠ s in 𝓝[U] t,
      ‖Y t * Y s - Y s * Y t‖^2 ≤ C * |s-t|^3 * K s) :
    ∀ t ∈ I, Commute (Y t) (v t) := by
  have hY := continuous_of_rate hy
  have ha : (fun s => Y s * v s) =ᵐ[volume.restrict (interior I)] (fun s => v s * Y s) := by
    filter_upwards [hu, ae_restrict_mem isOpen_interior.measurableSet,
      (countable_at U Y v K).ae_notMem (volume.restrict (interior I))] with s hs hI' hn
    exact of_not_not fun h => hn ⟨hs,hy s (interior_subset hI'),he s hs,h⟩
  have hi := Measure.eqOn_open_of_ae_eq ha isOpen_interior ((hY.mul hv).mono interior_subset)
    ((hv.mul hY).mono interior_subset)
  intro s hs
  exact hi.of_subset_closure (hY.mul hv) (hv.mul hY) interior_subset hI hs

/-- Countably many observation times may be missing. -/
theorem on_countable_compl (hI : I ⊆ closure (interior I)) (hu : (I \ U).Countable)
    (hy : ∀ t ∈ I, HasDerivAt Y (v t) t) (hv : ContinuousOn v I)
    (he : ∀ t ∈ U, ∃ C : ℝ, ∀ᶠ s in 𝓝[U] t,
      ‖Y t * Y s - Y s * Y t‖^2 ≤ C * |s-t|^3 * K s) :
    ∀ t ∈ I, Commute (Y t) (v t) := by
  refine on_conull hI ?_ hy hv he
  filter_upwards [hu.ae_notMem (volume.restrict (interior I)),
    ae_restrict_mem isOpen_interior.measurableSet] with s hn hs
  exact of_not_not fun h => hn ⟨interior_subset hs, h⟩

theorem on_Icc (hab : a < b) (hy : ∀ t ∈ Icc a b, HasDerivAt Y (v t) t)
    (hv : ContinuousOn v (Icc a b))
    (he : ∀ t ∈ Icc a b, ∃ C : ℝ, ∀ᶠ s in 𝓝[Icc a b] t,
      ‖Y t * Y s - Y s * Y t‖^2 ≤ C * |s-t|^3 * K s) :
    ∀ t ∈ Icc a b, Commute (Y t) (v t) :=
  on_countable_compl (closure_interior_Icc hab.ne).symm.subset (by simp) hy hv he

theorem on_open (ho : IsOpen I) (hy : ∀ t ∈ I, HasDerivAt Y (v t) t)
    (hv : ContinuousOn v I)
    (he : ∀ t ∈ I, ∃ C : ℝ, ∀ᶠ s in 𝓝[I] t,
      ‖Y t * Y s - Y s * Y t‖^2 ≤ C * |s-t|^3 * K s) :
    ∀ t ∈ I, Commute (Y t) (v t) := by
  intro t ht
  exact of_not_not fun hn => uncountable_of_failure ho hy hv ht hn (countable_v hy he)

#print axioms uncountable_of_failure
#print axioms on_conull
#print axioms on_countable_compl
#print axioms on_Icc
#print axioms on_open
end ADM.Slice.Sparse

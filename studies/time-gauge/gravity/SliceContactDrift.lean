import SliceContact
import SliceDrift

/-! # Contact obstruction for a bounded Heisenberg detector -/
noncomputable section
namespace ADM.Slice.ContactAt
open Filter MeasureTheory Set
open scoped Topology
open Quantum.TorusUnitary (Path)
attribute [local instance] Quantum.TorusUnitary.Path.realE
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  {A : Path E} {h t : ℝ} {Y : E →L[ℂ] E} {R : ℝ → α → (E →L[ℂ] E)}

/-- Motion of a bounded time-independent detector rules out this class of
local descriptions at fixed positive h. Only interior times matter. -/
theorem view_fixed (hh : 0 < h) (hY : IsSelfAdjoint Y)
    (hc : ∀ᵐ r ∂volume.restrict (uIoo 0 t), ∃ C, ContactAt μ R (view A h Y) r C) :
    view A h Y t = Y := by
  by_cases ht : 0 = t
  · rw [← ht,view_zero]
  have hd : deriv (view A h Y) = velocity A h Y :=
    funext fun r => (view_deriv A h Y r).deriv
  have hs := on_Icc (inf_lt_sup.mpr ht) hc
    (fun r _ => (view_deriv A h Y r).differentiableAt)
    (hd.symm ▸ (velocity_continuous A h Y).continuousOn)
  rw [hd] at hs
  exact drift_zero A hh hY t hs

/-- Direct version for a density specified separately on each slice.
The L² norm and cone coefficient may vary without a common bound. -/
theorem view_fixed_of_slices (hh : 0 < h) (hY : IsSelfAdjoint Y)
    (hm : ∀ r ∈ uIoo 0 t, Integrable (R r) μ ∧ view A h Y r = ∫ x, R r x ∂μ)
    (hq : ∀ r ∈ uIoo 0 t, Integrable (fun x => ‖R r x‖^2) μ)
    (hc : ∀ r ∈ uIoo 0 t, ∃ C : ℝ, ∀ s ∈ uIoo 0 t,
      ContactSets μ μ (R r) (R s) (C * |s - r|^3)) :
    view A h Y t = Y := by
  apply view_fixed (μ := μ) (R := R) hh hY
  filter_upwards [ae_restrict_mem (s := uIoo 0 t) measurableSet_Ioo] with r hr
  obtain ⟨C,hC⟩ := hc r hr
  have ho : ∀ᶠ s in 𝓝 r, s ∈ uIoo 0 t := isOpen_Ioo.mem_nhds hr
  have hp := ho.filter_mono (nhdsWithin_le_nhds (s := {r}ᶜ))
  exact ⟨C,ho.mono hm,hp.mono hq,hp.mono hC⟩

#print axioms view_fixed
#print axioms view_fixed_of_slices

end ADM.Slice.ContactAt

import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # A difference interval without measurability of the fit set or of the costs -/
noncomputable section
namespace ADM.Slice
open Filter Set MeasureTheory
open scoped Topology Pointwise
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000
namespace QuietSets

theorem some_positive {ι : Type*} [Countable ι] {A : Set ℝ} (hA : 0 < volume A)
    (B : ι → Set ℝ) (hb : A ⊆ ⋃ i, B i) : ∃ i, 0 < volume (B i) := by
  by_contra! h
  exact hA.not_ge ((measure_mono hb).trans (measure_iUnion_null
    (fun i => le_antisymm (h i) bot_le)).le)

theorem bounded_part {A : Set ℝ} (hA : 0 < volume A) (K L : ℝ → ℝ) :
    ∃ S ⊆ A, 0 < volume S ∧ ∃ n : ℕ, ∀ t ∈ S, K t ≤ n ∧ L t ≤ n := by
  let B (n : ℕ) := {t ∈ A | K t ≤ n ∧ L t ≤ n}
  have hb : A ⊆ ⋃ n, B n := by
    intro t ht
    obtain ⟨n,hn⟩ := exists_nat_gt (max (K t) (L t))
    exact mem_iUnion.mpr ⟨n,ht,max_le_iff.mp hn.le⟩
  obtain ⟨n,hn⟩ := some_positive hA B hb
  exact ⟨B n,fun _ h => h.1,hn,n,fun _ h => h.2⟩

/-- For arbitrary S of positive outer measure, every closed set D
containing S−S contains a neighborhood of zero. Steinhaus is applied
only to the closed, measurable, positive-measure set closure S. -/
theorem difference_nhds {S D : Set ℝ} (hs : 0 < volume S) (hd : IsClosed D)
    (h : ∀ s ∈ S, ∀ t ∈ S, s-t ∈ D) : D ∈ 𝓝 (0:ℝ) := by
  have hc : 0 < volume (closure S) := hs.trans_le (measure_mono subset_closure)
  apply mem_of_superset (Measure.sub_mem_nhds_zero_of_addHaar_pos volume (closure S)
    isClosed_closure.measurableSet hc)
  intro r hr
  obtain ⟨s,hs',t,ht',rfl⟩ := Set.mem_sub.mp hr
  have hy (a : ℝ) (ha : a ∈ S) : a-t ∈ D := by
    exact closure_minimal (t := (fun b => a-b) ⁻¹' D) (fun b hb => h a ha b hb)
      (hd.preimage (continuous_const.sub continuous_id)) ht'
  exact closure_minimal (t := (fun a => a-t) ⁻¹' D) hy
    (hd.preimage (continuous_id.sub continuous_const)) hs'

#print axioms some_positive
#print axioms bounded_part
#print axioms difference_nhds
end QuietSets
end ADM.Slice

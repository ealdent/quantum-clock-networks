import SliceCausalRead
import SliceVolume
import SliceContactBound

/-! # Cubic volume of the possible noncommutation region for two metric readings -/
noncomputable section
namespace ADM.Slice
open Filter Set MeasureTheory Pair
open scoped Topology Real
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1100000

/-- A deterministic bound on the exceptional region with no measurability or
boundedness assumptions on the readings. -/
theorem contact_of_cone {A : Type*} [NormedRing A] {F H : X → A} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ slopeBox, ∀ y ∈ slopeBox, r < ConeGraph.gap x y → Commute (F x) (H y)) :
    ContactSets (volume.restrict slopeBox) (volume.restrict slopeBox) F H
      ((2*π / Real.sqrt 2)^3 * r^3) := by
  have hm : MeasurableSet slopeBox := measurableSet_Icc
  filter_upwards [ae_restrict_mem hm] with x hx
  refine ⟨coneCell x r, measurableSet_coneCell x r, ?_, ?_⟩
  · have hsub : coneCell x r ⊆ slopeBox := fun _ hz => hz.1
    rw [measureReal_restrict_apply (measurableSet_coneCell x r), inter_eq_left.mpr hsub]
    exact coneCell_volume_le hx hr
  · filter_upwards [ae_restrict_mem hm] with y hy
    intro hnot
    apply h x hx y hy
    apply ConeGraph.gap_gt_iff.mpr
    by_contra! he
    exact hnot ⟨hy,he⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {G : Pair.Field E} {g : ℝ → X → Block E} {f : Frame} {t : ℝ}

namespace GraphLaw

/-- A uniform contact coefficient for any pair of local readings of the inverse
and covariant metric entries. Symmetry and block inversion are tested only on
the two designated slices. -/
theorem contact (c : GraphLaw f t G) (ht : OnBox G g t) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, OnBox G g s → ∀ {F H : X → Op E},
      LocalRead (jointReads G g) t F → LocalRead (jointReads G g) s H →
      ContactSets (volume.restrict slopeBox) (volume.restrict slopeBox) F H
        (C * |s - t|^3) := by
  obtain ⟨B,hB,hcone⟩ := c.cone
  refine ⟨(2*π / Real.sqrt 2)^3 * B^3, by positivity, ?_⟩
  intro s hs F H hF hH
  rw [mul_assoc, ← mul_pow]
  apply contact_of_cone (by positivity)
  intro x hx y hy hgap
  exact hF.commute hH hx hy (ht.joint hs hx hy
    (hcone s x hx y hy hgap (ht.symmetric x hx) (hs.symmetric y hy)))

/-- The finite selections and moving scalar weights are arbitrary and independent
on the two sides, and the constant does not depend on them. -/
theorem contact_weighted (c : GraphLaw f t G) (ht : OnBox G g t) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, OnBox G g s →
      ∀ (I J : Finset (Index ⊕ Index)) (v w : Index ⊕ Index → ℝ → X → ℝ),
      ContactSets (volume.restrict slopeBox) (volume.restrict slopeBox)
        (weightedRead I (jointReads G g) v t) (weightedRead J (jointReads G g) w s)
        (C * |s - t|^3) := by
  obtain ⟨C,hC,h⟩ := c.contact ht
  exact ⟨C,hC,fun s hs I J v w => h s hs (LocalRead.weighted _ _ I v)
    (LocalRead.weighted _ _ J w)⟩

/-- For inverse-metric tests alone no block inverse is needed. -/
theorem contact_inverse (c : GraphLaw f t G)
    (ht : ∀ x ∈ slopeBox, ∀ u v, G t x u v = G t x v u) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, (∀ y ∈ slopeBox, ∀ u v, G s y u v = G s y v u) →
      ∀ {F H : X → Op E}, LocalRead (inverseReads G) t F → LocalRead (inverseReads G) s H →
      ContactSets (volume.restrict slopeBox) (volume.restrict slopeBox) F H
        (C * |s - t|^3) := by
  obtain ⟨B,hB,hcone⟩ := c.cone
  refine ⟨(2*π / Real.sqrt 2)^3 * B^3, by positivity, ?_⟩
  intro s hs F H hF hH
  rw [mul_assoc, ← mul_pow]
  apply contact_of_cone (by positivity)
  intro x hx y hy hgap
  apply hF.commute hH hx hy
  exact fun i j => tilt_entries_commute
    (hcone s x hx y hy hgap (ht x hx) (hs y hy)) i.1 i.2 j.1 j.2

end GraphLaw

#print axioms contact_of_cone
#print axioms GraphLaw.contact
#print axioms GraphLaw.contact_weighted
#print axioms GraphLaw.contact_inverse

end ADM.Slice

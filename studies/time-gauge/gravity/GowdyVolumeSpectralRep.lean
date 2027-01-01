import GowdyVolumeSpectralProjection
import GowdyVolumeSpectralMeasure

/-! # Projections representing measurable sets

A representing projection commutes with every initial half-line and
recovers the scalar law. Applying it to a vector restricts that vector's
measure. This identity proves orthogonality and intersection, without
postulating a separate operator-valued measure. -/

noncomputable section
namespace ADM.Gowdy.VolumeSpectral
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2900

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

namespace Family

variable {F : Family E} {S T : Set ℝ} {A B : E →L[ℂ] E}

structure Represents (F : Family E) (S : Set ℝ) (A : E →L[ℂ] E) : Prop where
  measurable : MeasurableSet S
  projection : Projection A
  commute : ∀ t x, F.P t (A x) = A (F.P t x)
  mass : ∀ x, ‖A x‖^2 = (F.μ x).real S

theorem half (F : Family E) (t : ℝ) : F.Represents (Iic t) (F.P t) :=
  ⟨measurableSet_Iic,F.projection t,
    fun s x => by rw [F.mul_apply,F.mul_apply,min_comm],fun x => (F.real_Iic x t).symm⟩

theorem interval (F : Family E) {s t : ℝ} (hst : s ≤ t) :
    F.Represents (Ioc s t) (F.P t - F.P s) := by
  obtain ⟨hp,he⟩ := F.difference hst
  refine ⟨measurableSet_Ioc,hp,?_,?_⟩
  · intro u x
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,map_sub,
      (F.half t).commute,(F.half s).commute]
  intro x
  rw [he,measureReal_def,F.μ_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr (F.mono x hst))]

theorem empty (F : Family E) : F.Represents ∅ 0 := by
  refine ⟨MeasurableSet.empty,⟨IsSelfAdjoint.zero (E →L[ℂ] E),fun _ => rfl⟩,?_,?_⟩
  · intro t x
    simp
  intro x
  simp

theorem full (F : Family E) : F.Represents univ (ContinuousLinearMap.id ℂ E) :=
  ⟨MeasurableSet.univ,⟨IsSelfAdjoint.one (E →L[ℂ] E),fun _ => rfl⟩,
    fun _ _ => rfl,fun x => (F.real_univ x).symm⟩

theorem μ_project (F : Family E) (x : E) (s : ℝ) :
    F.μ (F.P s x) = (F.μ x).restrict (Iic s) := by
  symm
  apply F.μ_unique
  intro t
  rw [Measure.restrict_apply measurableSet_Iic,Iic_inter_Iic,F.μ_Iic,F.mul_apply]

namespace Represents

theorem law (h : F.Represents S A) (x : E) :
    F.μ x S = ENNReal.ofReal (‖A x‖^2) := by
  rw [h.mass,ofReal_measureReal]

theorem restrict (h : F.Represents S A) (x : E) :
    F.μ (A x) = (F.μ x).restrict S := by
  symm
  apply F.μ_unique
  intro t
  rw [h.commute,← h.law,F.μ_project,Measure.restrict_apply h.measurable,
    Measure.restrict_apply measurableSet_Iic,inter_comm]

theorem le (ha : F.Represents S A) (hb : F.Represents T B) (hst : S ⊆ T) (x : E) :
    ‖A x‖^2 ≤ ‖B x‖^2 := by
  rw [ha.mass,hb.mass]
  exact measureReal_mono hst

theorem nested (ha : F.Represents S A) (hb : F.Represents T B) (hst : S ⊆ T) (x : E) :
    A (B x) = A x ∧ B (A x) = A x :=
  ha.projection.nested hb.projection (ha.le hb hst) x

theorem unique (ha : F.Represents S A) (hb : F.Represents S B) : A = B := by
  ext x
  exact (ha.nested hb Subset.rfl x).1.symm.trans (hb.nested ha Subset.rfl x).2

theorem product_mass (ha : F.Represents S A) (hb : F.Represents T B) (x : E) :
    ‖A (B x)‖^2 = (F.μ x).real (S ∩ T) := by
  rw [ha.mass,hb.restrict,measureReal_restrict_apply ha.measurable]

theorem product (ha : F.Represents S A) (hb : F.Represents T B)
    {C : E →L[ℂ] E} (hc : F.Represents (S ∩ T) C) (x : E) :
    A (B x) = C x := by
  have he : C (A (B x)) = C x := by
    rw [(hc.nested ha inter_subset_left _).1,(hc.nested hb inter_subset_right x).1]
  have hm : ‖A (B x)‖^2 ≤ ‖C (A (B x))‖^2 := by
    rw [he,ha.product_mass hb,hc.mass]
  exact (hc.projection.fixed hm).symm.trans he

theorem disjoint (ha : F.Represents S A) (hb : F.Represents T B) (hd : Disjoint S T)
    (x : E) : A (B x) = 0 := by
  have hc : F.Represents (S ∩ T) 0 := by rw [disjoint_iff_inter_eq_empty.mp hd]; exact F.empty
  exact ha.product hb hc x

theorem compl (ha : F.Represents S A) :
    F.Represents Sᶜ (ContinuousLinearMap.id ℂ E - A) := by
  refine ⟨ha.measurable.compl,ha.projection.compl,?_,?_⟩
  · intro t x
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,map_sub,ha.commute]
  intro x
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,ha.projection.residual,
    ha.mass,measureReal_compl ha.measurable,F.real_univ]

theorem union (ha : F.Represents S A) (hb : F.Represents T B) (hd : Disjoint S T) :
    F.Represents (S ∪ T) (A+B) := by
  obtain ⟨hp,he⟩ := ha.projection.disjoint_sum hb.projection (ha.disjoint hb hd)
    (hb.disjoint ha hd.symm)
  refine ⟨ha.measurable.union hb.measurable,hp,?_,?_⟩
  · intro t x
    simp only [ContinuousLinearMap.add_apply,map_add,ha.commute,hb.commute]
  intro x
  rw [he,ha.mass,hb.mass,measureReal_union hd hb.measurable]

end Represents

#print axioms Represents
#print axioms Represents.measurable
#print axioms Represents.projection
#print axioms Represents.commute
#print axioms Represents.mass
#print axioms half
#print axioms interval
#print axioms empty
#print axioms full
#print axioms μ_project
#print axioms Represents.law
#print axioms Represents.restrict
#print axioms Represents.le
#print axioms Represents.nested
#print axioms Represents.unique
#print axioms Represents.product_mass
#print axioms Represents.product
#print axioms Represents.disjoint
#print axioms Represents.compl
#print axioms Represents.union

end Family
end ADM.Gowdy.VolumeSpectral

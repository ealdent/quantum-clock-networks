import GowdyVolumeSpectralEvent
import Mathlib.MeasureTheory.VectorMeasure.Basic

/-! # Uniqueness of the strong Borel extension

For each input, the projected vector is a countably additive vector
measure in Mathlib. Equality on closed lower half-lines suffices for
uniqueness, including the total vector. Thus every bounded intertwiner
of the resolutions also intertwines their Borel projections. -/

noncomputable section
namespace ADM.Gowdy.VolumeSpectral
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2900

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem vector_univ {X : Type*} [NormedAddCommGroup X] {v w : VectorMeasure ℝ X}
    (h : ∀ t, v (Iic t) = w (Iic t)) : v univ = w univ := by
  let U (n : ℕ) := Iic (n:ℝ)
  have hm : Monotone U := fun _ _ hnm => Iic_subset_Iic.mpr (Nat.cast_le.mpr hnm)
  have hc (n : ℕ) : MeasurableSet (U n) := measurableSet_Iic
  have hu : (⋃ n, disjointed U n) = univ := by
    rw [iUnion_disjointed,eq_univ_iff_forall]
    intro x
    obtain ⟨n,hn⟩ := exists_nat_gt x
    exact mem_iUnion.mpr ⟨n,hn.le⟩
  have he (n : ℕ) : v (disjointed U n) = w (disjointed U n) := by
    cases n with
    | zero => rw [disjointed_zero]; exact h _
    | succ n =>
      have hh : disjointed U (n+1) = U (n+1) \ U n := hm.disjointed_succ (not_isMax n)
      rw [hh,VectorMeasure.of_diff (hc n) (hc _) (hm (Nat.le_succ n)),
        VectorMeasure.of_diff (hc n) (hc _) (hm (Nat.le_succ n))]
      exact congrArg₂ (· - ·) (h _) (h _)
  have hv := v.m_iUnion (MeasurableSet.disjointed hc) (disjoint_disjointed U)
  have hw := w.m_iUnion (MeasurableSet.disjointed hc) (disjoint_disjointed U)
  simp_rw [he,hu] at hv
  rw [hu] at hw
  exact hv.unique hw

theorem vector_ext {X : Type*} [NormedAddCommGroup X] {v w : VectorMeasure ℝ X}
    (h : ∀ t, v (Iic t) = w (Iic t)) : v = w := by
  have hg : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom (range Iic) :=
    BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ)
  apply VectorMeasure.ext
  refine MeasurableSpace.induction_on_inter (C := fun S _ => v S = w S)
    hg isPiSystem_Iic (by simp) ?_ ?_ ?_
  · rintro _ ⟨t,rfl⟩
    exact h t
  · intro S hS he
    rw [compl_eq_univ_diff,VectorMeasure.of_diff hS MeasurableSet.univ (subset_univ S),
      VectorMeasure.of_diff hS MeasurableSet.univ (subset_univ S),he,vector_univ h]
  intro U hd hu he
  have hv := v.m_iUnion hu hd
  simp_rw [he] at hv
  exact hv.unique (w.m_iUnion hu hd)

namespace Family

variable (F : Family E)

def vector (x : E) : VectorMeasure ℝ E := by
  classical
  refine
    { measureOf' := fun S => if hS : MeasurableSet S then F.event hS x else 0
      empty' := by simp [F.event_empty]
      not_measurable' := fun _ hn => dif_neg hn
      m_iUnion' := ?_ }
  intro U hu hd
  have hf : (fun i => if hS : MeasurableSet (U i) then F.event hS x else 0) =
      (fun i => F.event (hu i) x) := funext fun i => dif_pos (hu i)
  rw [dif_pos (MeasurableSet.iUnion hu),hf]
  exact F.event_hasSum U hu hd x

theorem vector_apply (x : E) {S : Set ℝ} (hS : MeasurableSet S) :
    F.vector x S = F.event hS x := by
  classical
  exact dif_pos hS

theorem vector_Iic (x : E) (t : ℝ) : F.vector x (Iic t) = F.P t x := by
  rw [F.vector_apply x measurableSet_Iic,F.event_Iic]

theorem vector_univ (x : E) : F.vector x univ = x := by
  rw [F.vector_apply x MeasurableSet.univ,F.event_univ]
  rfl

theorem vector_unique (x : E) {v : VectorMeasure ℝ E} (h : ∀ t, v (Iic t) = F.P t x) :
    v = F.vector x := vector_ext fun t => (h t).trans (F.vector_Iic x t).symm

theorem intertwine {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (G : Family K) (T : E →L[ℂ] K) (h : ∀ t x, T (F.P t x) = G.P t (T x))
    {S : Set ℝ} (hS : MeasurableSet S) (x : E) :
    T (F.event hS x) = G.event hS (T x) := by
  have he : (F.vector x).mapRange T.toLinearMap.toAddMonoidHom T.continuous = G.vector (T x) := by
    apply G.vector_unique
    intro t
    change T (F.vector x (Iic t)) = _
    rw [F.vector_Iic,h]
  rw [← F.vector_apply x hS,← G.vector_apply (T x) hS,← he]
  rfl

end Family

#print axioms vector_ext
#print axioms Family.vector
#print axioms Family.vector_apply
#print axioms Family.vector_Iic
#print axioms Family.vector_univ
#print axioms Family.vector_unique
#print axioms Family.intertwine

end ADM.Gowdy.VolumeSpectral

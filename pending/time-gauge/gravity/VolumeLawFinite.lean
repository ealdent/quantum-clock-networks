import VolumeLawSharp
import VolumeLawOrbit

/-! # A finite spatial gauge obstruction and its countable boundary
Every seed law yields a new law equivalent to its translates by each
word in the four letters. Their bounded distortion does not imply equality.
-/
noncomputable section
namespace ADM.VolumeLaw
open Quantum MeasureTheory Set
open scoped ENNReal
attribute [local instance] cylinders
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 210000

variable {u : ℝ}

theorem word_upper (hu : |u| < 1) (ν : Measure Q) (w : List Letter) :
    (orbitLaw hu ν).map (act hu w) ≤ (8 : ℝ≥0∞)^w.length • orbitLaw hu ν := by
  induction w with
  | nil => rw [act,Measure.map_id,List.length_nil,pow_zero,one_smul]
  | cons l w ih =>
    rw [act,← Measure.map_map (letter_measurable hu l) (act_measurable hu w)]
    apply le_trans (Measure.map_mono ih (letter_measurable hu l))
    rw [Measure.map_smul,List.length_cons,pow_succ,← smul_smul]
    intro s
    simp only [Measure.smul_apply,smul_eq_mul]
    have h := letter_bound hu ν l s
    rw [Measure.smul_apply,smul_eq_mul] at h
    exact mul_le_mul_of_nonneg_left h bot_le

theorem word_lower (hu : |u| < 1) (ν : Measure Q) (w : List Letter) :
    orbitLaw hu ν ≤ (8 : ℝ≥0∞)^w.length • (orbitLaw hu ν).map (act hu w) := by
  have h := Measure.map_mono (word_upper hu ν (reverseWord w)) (act_measurable hu w)
  have e := act_inverse hu (reverseWord w)
  rw [reverse_reverse] at e
  rw [Measure.map_map (act_measurable hu w) (act_measurable hu _),e,Measure.map_id,
    Measure.map_smul] at h
  simpa only [reverseWord,List.length_reverse,List.length_map] using h

theorem quasi_invariant (hu : |u| < 1) (ν : Measure Q) {f : Q → Q} (h : f ∈ generated hu) :
    (orbitLaw hu ν).map f ≪ orbitLaw hu ν ∧ orbitLaw hu ν ≪ (orbitLaw hu ν).map f := by
  obtain ⟨w,rfl⟩ := h
  exact ⟨Measure.absolutelyContinuous_of_le_smul (word_upper hu ν w),
    Measure.absolutelyContinuous_of_le_smul (word_lower hu ν w)⟩

theorem finite_boundary (hp : 0 < u) (hu : |u| < 1) (ν : Measure Q) [IsProbabilityMeasure ν] :
    ∃ ρ : Measure Q, IsProbabilityMeasure ρ ∧ (2⁻¹ : ℝ≥0∞) • ν ≤ ρ ∧
      (∀ f ∈ generated hu, ρ.map f ≪ ρ ∧ ρ ≪ ρ.map f) ∧
      (¬ ∀ f ∈ generated hu, ρ.map f = ρ) ∧
      floorBound u < discrepancy (ρ.map normalized) hu := by
  refine ⟨orbitLaw hu ν,inferInstance,dominates_seed _ _,fun _ h => quasi_invariant hu ν h,
    ?_,cylinder_strict _ hp hu⟩
  intro h
  exact no_cylinder_law _ hp hu (fun i => h _ (generators_mem hu i))

#print axioms no_cylinder_law
#print axioms smooth_minimax
#print axioms word_upper
#print axioms word_lower
#print axioms quasi_invariant
#print axioms finite_boundary
end ADM.VolumeLaw

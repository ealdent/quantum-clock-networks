import SlicePencil

/-! # A positive two-sided norm gap for every nonzero tilt scale -/
noncomputable section
namespace ADM.Slice
open Filter Pair GroupLaw
open scoped Topology
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {A B C W Y Z : Op E}

namespace Pencil

omit [CompleteSpace E] in
theorem interpolate (W Y Z : Op E) {t : ℝ} (ht : t ≠ 0) :
    ∃ a b c : ℝ, eval W Y Z 1 = a • eval W Y Z t + b • eval W Y Z (-t) + c • W := by
  have h₁ : eval W Y Z t - eval W Y Z (-t) = (2*t) • Y := by unfold eval; module
  have h₂ : eval W Y Z t + eval W Y Z (-t) + (-2:ℝ) • W =
      (2*t^2) • Z := by unfold eval; module
  let a := (2*t)⁻¹
  let b := (2*t^2)⁻¹
  refine ⟨a+b,b-a,1-2*b,?_⟩
  calc
    _ = W + a • (eval W Y Z t - eval W Y Z (-t)) +
        b • (eval W Y Z t + eval W Y Z (-t) + (-2:ℝ) • W) := by
      rw [h₁,h₂,inv_smul_smul₀ (mul_ne_zero two_ne_zero ht),
        inv_smul_smul₀ (mul_ne_zero two_ne_zero (pow_ne_zero _ ht))]
      simp [eval]
    _ = _ := by module

/-- A preassigned noncommuting observable cannot be approached simultaneously
from the two exact commutants, even on a sparse sequence of nonzero scales. -/
theorem gap (ha : Commute A W) (hne : ¬ Commute A (eval W Y Z 1)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (t : ℝ), t ≠ 0 →
      IsSelfAdjoint W → IsSelfAdjoint (eval W Y Z t) → IsSelfAdjoint (eval W Y Z (-t)) →
      Commute (eval W Y Z t) (eval W Y Z (-t)) → Commute (eval W Y Z t) W →
      Commute (eval W Y Z (-t)) W →
      ∀ B C : Op E, Commute B (eval W Y Z t) → Commute C (eval W Y Z (-t)) →
        δ ≤ ‖A-B‖ + ‖A-C‖ := by
  obtain ⟨r,hr⟩ : ∃ r : ℝ, ¬ Commute A (kick r (eval W Y Z 1)) := by
    by_contra! h
    exact hne (commute_of_kicks (fun r => (h r).symm)).symm
  let P := kick r (eval W Y Z 1)
  have hn : A*P-P*A ≠ 0 := sub_ne_zero.mpr (fun hh => hr hh)
  refine ⟨‖A*P-P*A‖/2,half_pos (norm_pos_iff.mpr hn),?_⟩
  intro t ht hw hp hm hpm hpw hmw B C hb hc
  obtain ⟨a,b,c,he⟩ := interpolate W Y Z ht
  have h := three_bound hp hm hw hpm hpw hmw hb hc ha r a b c
  dsimp only at h
  rw [← he] at h
  unfold P
  linarith only [h]

end Pencil

/-- A noncommuting bounded horizontal coupling forces a fixed directional
jump. The direction and the gap are independent of the tilt scale and of
the couplings chosen at the two tilted slices. -/
theorem tilt_pencil_gap {G : TiltMetric (Op E)}
    (hsym : ∀ u v, G u v = G v u)
    (hsa : ∀ p, IsSelfAdjoint (G (tiltCovector p) (tiltCovector p)))
    (hcomm : ∀ p q, Commute (G (tiltCovector p) (tiltCovector p))
      (G (tiltCovector q) (tiltCovector q)))
    (ha : Commute A (G (tiltCovector 0) (tiltCovector 0)))
    {u v : V} (hne : ¬ Commute A (G u v)) :
    ∃ p : X, ∃ δ : ℝ, 0 < δ ∧ ∀ (t : ℝ), t ≠ 0 → ∀ B C : Op E,
      Commute B (G (tiltCovector (t • p)) (tiltCovector (t • p))) →
      Commute C (G (tiltCovector ((-t) • p)) (tiltCovector ((-t) • p))) →
        δ ≤ ‖A-B‖ + ‖A-C‖ := by
  obtain ⟨p,hp⟩ : ∃ p : X, ¬ Commute A (G (tiltCovector p) (tiltCovector p)) := by
    by_contra! h
    exact hne (tilt_polarize hsym (Eventually.of_forall fun p => (h p).symm) u v).symm
  have he := Pencil.tilt_eval G p 1
  rw [one_smul] at he
  rw [he] at hp
  obtain ⟨δ,hd,h⟩ := Pencil.gap ha hp
  refine ⟨p,δ,hd,fun t ht => ?_⟩
  have hh := h t ht
  simp only [← Pencil.tilt_eval] at hh
  exact hh (hsa _) (hsa _) (hsa _) (hcomm _ _) (hcomm _ _) (hcomm _ _)

#print axioms Pencil.interpolate
#print axioms Pencil.gap
#print axioms tilt_pencil_gap

end ADM.Slice

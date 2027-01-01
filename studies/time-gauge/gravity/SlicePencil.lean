import SlicePencilExtract

/-! # Freezing a norm-continuous metric coupling without a continuity modulus -/
noncomputable section
namespace ADM.Slice
open Filter Pair GroupLaw
open scoped Topology
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {A B C W Y Z : Op E}

variable {G : TiltMetric (Op E)}

namespace Pencil

omit [CompleteSpace E] in
/-- A tilt along one spatial direction is a genuine quadratic pencil. -/
theorem tilt_eval (G : TiltMetric (Op E)) (p : X) (t : ℝ) :
    G (tiltCovector (t • p)) (tiltCovector (t • p)) =
      eval (G (tiltCovector 0) (tiltCovector 0))
        (G (tiltCovector 0) (0,-p) + G (0,-p) (tiltCovector 0))
        (G (0,-p) (0,-p)) t := by
  have he : tiltCovector (t • p) = tiltCovector 0 + t • ((0,-p) : V) := by
    ext <;> simp [tiltCovector]
  rw [he]
  simp only [eval,map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply]
  module

/-- Only the diagonal quadratic probes on the chosen line enter here.
No symmetry or self-adjointness of the coupling is imposed. -/
theorem tilt_line (p : X) {F : ℝ → Op E}
    (hs : ∀ᶠ t in 𝓝 (0:ℝ), IsSelfAdjoint (G (tiltCovector (t • p)) (tiltCovector (t • p))))
    (hp : ∀ᶠ t in 𝓝 (0:ℝ), let Y := fun r : ℝ => G (tiltCovector (r • p)) (tiltCovector (r • p))
      Commute (Y t) (Y (-t)) ∧ Commute (Y t) (Y 0))
    (hc : ContinuousAt F 0)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), Commute (F t) (G (tiltCovector (t • p)) (tiltCovector (t • p)))) :
    Commute (F 0) (G (tiltCovector p) (tiltCovector p)) := by
  simp only [tilt_eval,eval_zero] at hs hp h
  simpa only [← tilt_eval,one_smul] using all hc hs hp h 1

end Pencil

/-- Even different couplings along each tilt line suffice provided their values
agree at the horizontal jet. -/
theorem tilt_pencil_along {B : Op E}
    (hsym : ∀ u v, G u v = G v u)
    (hsa : ∀ p, IsSelfAdjoint (G (tiltCovector p) (tiltCovector p)))
    (hcomm : ∀ p q, Commute (G (tiltCovector p) (tiltCovector p))
      (G (tiltCovector q) (tiltCovector q)))
    (h : ∀ᶠ p in 𝓝 (0:X), ∃ F : ℝ → Op E, F 0 = B ∧ ContinuousAt F 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), Commute (F t) (G (tiltCovector (t • p)) (tiltCovector (t • p))))
    (u v : V) : Commute B (G u v) := by
  apply Commute.symm
  apply tilt_polarize hsym _ u v
  filter_upwards [h] with p hp
  obtain ⟨F,he,hc,hm⟩ := hp
  rw [← he]
  exact (Pencil.tilt_line p (Eventually.of_forall fun _ => hsa _)
    (Eventually.of_forall fun _ => ⟨hcomm _ _,hcomm _ _⟩) hc hm).symm

/-- Rigidity for a single norm-continuous family of couplings. -/
theorem tilt_pencil {A : X → Op E}
    (hsym : ∀ u v, G u v = G v u)
    (hsa : ∀ u v, IsSelfAdjoint (G u v))
    (hcomm : ∀ u v w z, Commute (G u v) (G w z))
    (hc : ContinuousAt A 0)
    (h : ∀ᶠ p in 𝓝 (0:X), Commute (A p) (G (tiltCovector p) (tiltCovector p)))
    (u v : V) : Commute (A 0) (G u v) := by
  apply tilt_pencil_along hsym (fun _ => hsa _ _) (fun _ _ => hcomm _ _ _ _) _ u v
  refine Eventually.of_forall fun p => ⟨fun t : ℝ => A (t • p), congrArg A (zero_smul ℝ p), ?_, ?_⟩
  · exact hc.comp_of_eq (continuousAt_id.smul continuousAt_const) (zero_smul ℝ p)
  · have ht : Tendsto (fun t : ℝ => t • p) (𝓝 0) (𝓝 0) := by
      simpa only [id_eq,zero_smul] using (continuous_id.smul (continuous_const (y := p))).tendsto (0:ℝ)
    exact ht.eventually h

#print axioms Pencil.tilt_eval
#print axioms Pencil.tilt_line
#print axioms tilt_pencil_along
#print axioms tilt_pencil

end ADM.Slice

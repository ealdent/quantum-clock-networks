import Formal.ClockLampFrameExpand

/-!
Grouping preserves the score, overlap and squared weight.
These follow from the pulse identities and completeness rather
than a separate formula for the grouped coefficients.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFrame
open Readout Resonance Register Offset Apparatus Grouped

open scoped ComplexConjugate
open LampLimit
variable {A B I J : Type} [Fintype A] [Fintype B] [Fintype J]
variable (g : I → J) (p : Pattern A J) (q : Pattern B I)
variable [Fintype I] (w : I → ℂ) (c t : J → ℂ) (h : Combines w g univ q c)
include h

theorem score :
    (expand g p q).gain w (changePhase w g t) = p.gain c (c*t) := by
  simp only [Pattern.gain,contrast,original g p q w c h,changed g p q w c t h]
  exact congrArg (· / 2) (p.toDraw.project q.toDraw (fun i => |contrast c (c*t) (p.z i)|))

variable (r : p.Complete) (s : (expand g p q).Complete)
include r s

theorem pairing : overlapSum w (changePhase w g t) = overlapSum c (c*t) := by
  rw [← (expand g p q).gram s,← p.gram r]
  simp only [original g p q w c h,changed g p q w c t h]
  exact p.toDraw.first q.toDraw (fun i => pulse c (p.z i) * conj (pulse (c*t) (p.z i)))

theorem size : weight w = weight c := by
  rw [← (expand g p q).norm s,← p.norm r]
  simp only [original g p q w c h]
  exact p.toDraw.project q.toDraw (fun i => Complex.normSq (pulse c (p.z i)))

theorem equality (e : p.gain c (c*t) = LampLimit.edge c (c*t)) :
    (expand g p q).gain w (changePhase w g t) = LampLimit.edge w (changePhase w g t) := by
  rw [score g p q w c t h,LampLimit.edge,pairing g p q w c t h r s,size g p q w c h r s,e]
  rfl

end ClockNetwork.LampFrame

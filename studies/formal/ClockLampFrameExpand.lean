import Formal.ClockLampFrameGroups

/-!
Combine independent phase choices inside and between groups.
Each distinct pair has zero correlation in at least one factor.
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

def expand : Pattern (A × B) I where
  toDraw := p.toDraw.prod q.toDraw
  z k i := p.z k.1 (g i) * q.z k.2 i
  unit k i := by rw [Complex.normSq_mul,p.unit,q.unit,one_mul]

omit [Fintype J] in
theorem correlations (i j : I) :
    (expand g p q).corr i j = p.corr (g i) (g j) * q.corr i j := by
  unfold Pattern.corr
  rw [← Draw.independent]
  apply congrArg ((p.toDraw.prod q.toDraw).avg)
  funext k
  simp only [expand,map_mul]
  ring

omit [Fintype J] in
theorem complete (h : p.Complete) (l : ∀ i j, i ≠ j → g i = g j → q.corr i j = 0) :
    (expand g p q).Complete := by
  intro i j d
  rw [correlations]
  by_cases e : g i = g j
  · rw [l i j d e,mul_zero]
  rw [h _ _ e,zero_mul]

variable [Fintype I] (w : I → ℂ) (c t : J → ℂ)
def changePhase (w : I → ℂ) (g : I → J) (t : J → ℂ) (i : I) := w i * t (g i)

theorem original (h : Combines w g univ q c) (k : A × B) :
    pulse w ((expand g p q).z k) = pulse c (p.z k.1) := by
  rw [pulse,pulse,← h k.2 (p.z k.1)]
  exact sum_congr rfl fun i _ => by simp only [expand]; ring

theorem changed (h : Combines w g univ q c) (k : A × B) :
    pulse (changePhase w g t) ((expand g p q).z k) = pulse (c*t) (p.z k.1) := by
  have e : pulse (c*t) (p.z k.1) = ∑ j, c j*(t j*p.z k.1 j) :=
    sum_congr rfl fun j _ => mul_assoc _ _ _
  rw [pulse,e,← h k.2 (fun j => t j*p.z k.1 j)]
  exact sum_congr rfl fun i _ => by simp only [expand,changePhase]; ring

end ClockNetwork.LampFrame

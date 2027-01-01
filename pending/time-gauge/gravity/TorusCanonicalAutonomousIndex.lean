import TorusCanonicalAutonomousEvolve
import TorusCanonicalAutonomousWindow
/-! # The actual instructions in increasing Hamming weight -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.Tidal
open Smear (Profile)
open Measurement (epoch)
open Pair.Sample (IsPOVM ev ev_eq)
open Spectrum (ArrayClock Protocol displacement_pos)
open Spectrum.Spectator (SilentShift pairKick)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 850000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}
variable {n k : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}
  {r t : Reading a} {g : ℕ → Reading a} {f : ℕ → ℕ → Reading a}


def height (k : ℕ) := 2*k+2
def bits (k : ℕ) := 3 * height k

def layer (k j : ℕ) : Step k :=
  if h : j ≤ k then .inl (.inl ⟨j,by omega⟩) else
    if h : j < height k then .inl (.inr ⟨j-(k+1),by unfold height at h; omega⟩) else .inr ()

theorem first_layer (k : ℕ) (i : Fin (k+1)) : layer k i.val = .inl (.inl i) := by
  rw [layer,dif_pos (by omega)]

theorem second_layer (k : ℕ) (i : Fin (k+1)) : layer k (k+1+i.val) = .inl (.inr i) := by
  rw [layer,dif_neg (by omega),dif_pos (by unfold height; omega)]
  congr 2
  exact Fin.ext (by simp)

theorem at_end {j k : ℕ} : layer k j = .inr () ↔ height k ≤ j := by
  unfold layer
  split
  · simp only [reduceCtorEq,false_iff]; unfold height; omega
  split
  · simp only [reduceCtorEq,false_iff]; omega
  exact iff_of_true rfl (by omega)

variable (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ) (k : ℕ)
    (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a)

theorem route : Route (program R n q d y h β r t l v k g f) (layer k) := by
  refine ⟨first_layer k 0,fun j => ?_⟩
  rcases lt_trichotomy j k with hj|rfl|hj
  · let i : Fin k := ⟨j,hj⟩
    exact Or.inr ⟨.inl (.inl i),(first_layer k i.castSucc).symm,(first_layer k i.succ).symm⟩
  · exact Or.inr ⟨.inr false,(first_layer j (Fin.last j)).symm,(second_layer j 0).symm⟩
  rcases lt_trichotomy j (k+1+k) with he|he|he
  · let i : Fin k := ⟨j-(k+1),by omega⟩
    have h₁ : j = k+1+i.castSucc.val := by simp [i]; omega
    have h₂ : j+1 = k+1+i.succ.val := by simp [i]; omega
    exact Or.inr ⟨.inl (.inr i),(second_layer k i.castSucc).symm.trans
      (congrArg (layer k) h₁.symm),(second_layer k i.succ).symm.trans
      (congrArg (layer k) h₂.symm)⟩
  · subst j
    exact Or.inr ⟨.inr true,(second_layer k (Fin.last k)).symm,(at_end.mpr (by unfold height; omega)).symm⟩
  · exact Or.inl ((at_end.mpr (by unfold height; omega)).trans
      (at_end.mpr (by unfold height; omega)).symm)

#print axioms first_layer
#print axioms second_layer
#print axioms at_end
#print axioms route

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous

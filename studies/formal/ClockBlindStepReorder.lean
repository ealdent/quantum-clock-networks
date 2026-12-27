import Formal.ClockBlindStepUse

/-!
A permutation of the port labels changes neither the energy sum nor the set of possible detector responses. This allows different internal pairings on the same physical inputs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BlindStep
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open OddFlip (qubit binary weights vector)
open ShellSign (Allowed)
open ToneRead (spin)
open PortPoly (Lab Wins Witness overlap skew)
open scoped Matrix ComplexConjugate Real
open BinarySign (mat)
open Filter Topology
variable {p t a u v : ℝ} {I Z : Type} [Fintype I] [Fintype Z]
variable {d : I → Fin 3} {W : Mat Lab} {T : Operator Z} {H : Mat Z}
variable {M : Operator (I → Lab)} {k n : ℕ}
open OddProbe (slots)
open BatchRead (Layout size)
open Polynomial
variable {P : ℝ[X]}
variable {f g : ℝ → ℝ → ℝ}
open PortRead (state prepared gain factor Response)
variable {i j : Fin 3} {S : Set ℝ}

def wires (e : Equiv.Perm I) : Equiv.Perm (I → Lab) :=
  Equiv.arrowCongr e.symm (Equiv.refl Lab)

theorem energy (e : Equiv.Perm I) (F : Lab → ℝ) :
    RayFrame.energy I F = RayFrame.energy I F ∘ wires e := by
  funext x
  exact (Equiv.sum_comp e (fun i => F (x i))).symm

theorem moved (e : Equiv.Perm I) (h : Fits M) : Fits (BatchRead.relabel (wires e) M) :=
  ⟨BatchRead.legal _ h.1,fun F => BatchRead.transports _ (energy e F) (h.2 F)⟩

theorem action (e : Equiv.Perm I) (M : Operator (I → Lab)) (A : I → Mat Lab) :
    RayFrame.read (BatchRead.relabel (wires e) M) A = RayFrame.read M (A ∘ e) := by
  have b : RayFrame.joint A =
      (RayFrame.joint (A ∘ e)).submatrix (wires e) (wires e) := by
    ext x y
    exact (Equiv.prod_comp e (fun i => A i (x i) (y i))).symm
  rw [RayFrame.read,b,BatchRead.born]
  rfl

theorem Signal.reorder (e : Equiv.Perm I) (h : Signal (d ∘ e) f) : Signal d f := by
  obtain ⟨b,p,k⟩ := h
  refine ⟨b,p,fun u r => ?_⟩
  obtain ⟨M,m,w⟩ := k u r
  refine ⟨_,moved e m,fun t z q a v W g => ?_⟩
  rw [action,action]
  exact w t z q a v W g

end ClockNetwork.BlindStep

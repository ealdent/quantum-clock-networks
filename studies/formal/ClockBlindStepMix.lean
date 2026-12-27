import Formal.ClockBlindStepSignal

/-!
Mixing two binary readers on the same slots implements linear combinations of their signed responses at sufficiently small overall scale.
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

theorem mix_fits {N : Operator (I → Lab)} (h : Fits M) (k : Fits N) :
    Fits (PortRead.mix (1/2) M N) := by
  refine ⟨PortRead.valid ⟨by norm_num,by norm_num⟩ h.1 k.1,fun L => ?_⟩
  simp only [PortRead.mix,BinarySign.mat,map_add,map_smul]
  exact ((h.2 L).smul_right _).add_right ((k.2 L).smul_right _)

theorem mixed (M N : Operator (I → Lab)) (a : I → Mat Lab) :
    RayFrame.read (PortRead.mix (1/2) M N) a =
    (RayFrame.read M a + RayFrame.read N a)/2 := by
  simp only [RayFrame.read,PortRead.mix,probability,map_smul,map_add,Matrix.smul_mul,
    add_mul,Matrix.trace_smul,Matrix.trace_add,smul_eq_mul,Complex.re_ofReal_mul,Complex.add_re]
  ring

theorem Signal.add (h : Signal d f) (k : Signal d g) :
    Signal d (fun t p => f t p + g t p) := by
  obtain ⟨b,q,r⟩ := h
  obtain ⟨c,j,s⟩ := k
  refine ⟨min b c/2,by positivity,fun u e => ?_⟩
  have v : |2*u| ≤ min b c := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith
  obtain ⟨M,m,o⟩ := r _ (le_min_iff.mp v).1
  obtain ⟨N,n,l⟩ := s _ (le_min_iff.mp v).2
  refine ⟨_,mix_fits m n,fun t a p y z W w => ?_⟩
  obtain ⟨r₁,r₂⟩ := o t a p y z W w
  obtain ⟨s₁,s₂⟩ := l t a p y z W w
  rw [mixed,mixed,r₁,r₂,s₁,s₂]
  constructor <;> ring

end ClockNetwork.BlindStep

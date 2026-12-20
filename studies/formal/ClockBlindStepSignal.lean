import Formal.ClockPortSetCompact

/-!
The reader receives labelled inputs at three equally spaced dates. The spacing is unknown to the detector. One common effect must produce the stated response for every spacing.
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

def date (d : I → Fin 3) (t : ℝ) : I → ℝ := slots t ∘ d

def Signal (d : I → Fin 3) (f : ℝ → ℝ → ℝ) :=
  ∃ b > (0:ℝ), ∀ u : ℝ, |u| ≤ b → ∃ M, Fits M ∧
    ∀ t ∈ Set.Ioo (0:ℝ) π, Response (date d t) M (fun p => u*f t p)

theorem Signal.agree (h : Signal d f) (e : ∀ t p, f t p = g t p) : Signal d g :=
  (show f = g from funext fun t => funext (e t)) ▸ h

theorem Signal.smul (h : Signal d f) (c : ℝ) : Signal d (fun t p => c*f t p) := by
  obtain ⟨b,k,g⟩ := h
  refine ⟨b/(|c|+1),by positivity,fun u r => ?_⟩
  have w : |u*c| ≤ b := by
    rw [abs_mul]
    linarith only [(le_div_iff₀ (by positivity : 0 < |c|+1)).mp r,abs_nonneg u]
  simpa only [mul_assoc] using g (u*c) w

local instance (priority := 2000) : DecidableEq (Fin 3) := fun x y => Classical.propDecidable (x=y)

theorem triple : Signal (id : Fin 3 → Fin 3) (fun t p => factor t * skew p) := by
  refine ⟨1,one_pos,fun u e => ⟨_,PortRead.fits e (OddMeter.legal Lab),?_⟩⟩
  intro t _ p r a W w
  obtain ⟨o,m⟩ := PortRead.initial t p r a W w
  change RayFrame.read _ (state _ (slots t) _ _) = _ ∧ RayFrame.read _ (state _ (-slots t) _ _) = _
  unfold RayFrame.read at o m ⊢
  rw [PortRead.calibrated (prepared r w _ _),PortRead.calibrated (prepared r w _ _),o,m]
  constructor <;> ring

theorem Signal.zero (h : Signal d f) : Signal d (fun _ _ => 0) :=
  (h.smul 0).agree (fun _ _ => zero_mul _)

end ClockNetwork.BlindStep

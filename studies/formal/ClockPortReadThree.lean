import Formal.ClockPortReadSwap

/-!
The conserved three-port test has a cubic bias. A random flip realizes any smaller signed multiple, simultaneously on all populations and both orientations.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortRead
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
variable {d : I → ℝ} {W : Mat Lab} {T : Operator Z} {H : Mat Z}
variable {M : Operator (I → Lab)} {k n : ℕ}
open OddProbe (slots)
open BatchRead (Layout size)
open Polynomial
variable {P : ℝ[X]}

local instance (priority := 2000) : DecidableEq (Fin 3) := fun x y => Classical.propDecidable (x=y)

def Response (d : I → ℝ) (M : Operator (I → Lab)) (f : ℝ → ℝ) :=
  ∀ p ∈ Set.Icc (0:ℝ) 1, ∀ a W, Allowed (UnitaryClock.total OddFlip.clock) W →
    RayFrame.read M (state p d a W) = 1/2 + f p ∧
    RayFrame.read M (state p (-d) a W) = 1/2 - f p

def Available (d : I → ℝ) (f : ℝ → ℝ) :=
  ∃ b > (0:ℝ), ∀ u : ℝ, |u| ≤ b → ∃ M, Fits M ∧ Response d M (fun p => u*f p)

theorem initial (t : ℝ) :
    Response (slots t) (OddMeter.meter Lab) (fun p => factor t * skew p) := by
  intro p h a W w
  have g := OddFlip.ready h.1 h.2
  have z : (OddScore.edge (ShellSign.list OddFlip.clock (qubit p) (slots t))).im =
      2*Real.sin t*gain t*skew p := by
    rw [OddProbe.edge,OddProbe.value,OddFlip.levels,OddProbe.triangle,weights_eq h]
    exact angle p t
  change OddMeter.rate _ _ _ _ _ _ = _ ∧ OddMeter.rate _ _ _ _ _ _ = _
  have k : OddScore.edge (ShellSign.list OddFlip.clock (qubit p) (-slots t)) =
      conj (OddScore.edge (ShellSign.list OddFlip.clock (qubit p) (slots t))) :=
    RayFrame.reflected (OddScore.mirror _ _ _) _
  rw [OddMeter.formula _ g _ _ w.1,OddMeter.formula _ g _ _ w.1,k,Complex.conj_im,z,factor]
  constructor <;> ring

theorem three (h : t ∈ Set.Ioo (0:ℝ) π) (a : ℝ) :
    Available (slots t) (fun p => skew p * a) := by
  have j := (gains h).2
  refine ⟨factor t/(|a|+1),by positivity,fun u e => ?_⟩
  let k := u*a/factor t
  have b : |k| ≤ 1 := by
    unfold k
    rw [abs_div,abs_mul,abs_of_pos j,div_le_iff₀ j,one_mul]
    linarith only [(le_div_iff₀ (by positivity : 0 < |a|+1)).mp e,abs_nonneg u]
  refine ⟨_,fits b (OddMeter.legal Lab),?_⟩
  intro p r v W w
  obtain ⟨o,m⟩ := initial t p r v W w
  unfold RayFrame.read at o m ⊢
  rw [calibrated (prepared r w _ _),calibrated (prepared r w _ _),o,m]
  unfold k
  constructor <;> field_simp <;> ring

end ClockNetwork.PortRead

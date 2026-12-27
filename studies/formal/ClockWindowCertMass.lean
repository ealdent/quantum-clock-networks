import Formal.ClockWindowCertGrid

/-!
A positive rule can be certified using rounded data alone. The
candidate weight vector need not be normalized or solve any exact
equation. Its residual must fit below every proposed weight.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WindowCert
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Real
variable {A G I : Type} [Fintype A]
variable {E : I → ℝ} {a L H r : ℝ} {ω : G → ℝ}

open Matrix
variable [Fintype G]

structure Positive (ω : G → ℝ) (T : ℝ) where
  t : Option G → ℝ
  B : Matrix (Option G) (Option G) ℝ
  M : Matrix (Option G) (Option G) ℝ
  v : Option G → ℝ
  r : ℝ
  q : ℝ
  δ : ℝ
  support : ∀ i, t i ∈ Set.Icc 0 (T/2)
  inverse : rows B r
  inverse_nn : 0 ≤ r
  defect : rows (1-B*M) q
  defect_nn : 0 ≤ q
  err_nn : 0 ≤ δ
  enclosure : ∀ i j, |M i j-moments ω t i j| ≤ δ
  small : q+r*(Fintype.card (Option G)*δ) < 1
  margin : ∀ i, (‖B *ᵥ target + (1-B*M) *ᵥ v - v‖ + r*(Fintype.card (Option G)*δ)*‖v‖) /
      (1-(q+r*(Fintype.card (Option G)*δ))) < v i

theorem Positive.sound {T : ℝ} (d : Positive ω T) : feasible ω (T/2) := by
  obtain ⟨p,g,y⟩ := robust (b:=target) (v:=d.v) (l:=0) d.inverse d.inverse_nn
    d.defect d.defect_nn d.err_nn d.enclosure d.small
    (fun i => by simpa only [zero_add] using d.margin i)
  exact solve d.support g (fun i => (y i).le)

end ClockNetwork.WindowCert

import Formal.ClockPortReadLayout

/-!
Realize every allowed antisymmetric polynomial up to an arbitrarily small nonzero scale. Only the rates of the final randomized decisions depend on its coefficients.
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
variable {f g : ℝ → ℝ}

theorem recursive (h : t ∈ Set.Ioo (0:ℝ) π) (k : ℕ) (a v : ℝ) {P : ℝ[X]}
    (w : Witness (2*k+2) P) :
    Available (layout t k).date (fun p => skew p * a + overlap p * (v * P.eval p)) := by
  induction k generalizing P a v with
  | zero =>
    rw [w.small]
    simp only [eval_zero,mul_zero,add_zero]
    exact linear h 0 a
  | succ k ih =>
    obtain ⟨b,Q,g,r⟩ := (w.raise (n:=2*(k+1)+2)
      (show 2*(k+1)+2 ≤ 2*k+2+2 by omega)).reduce (by omega)
    have m := ih (a + v/gain t*b) (v/gain t) g
    have y := branch t _ m (linear h k a)
    have l : (fun p => skew p * a + overlap p * (v*P.eval p)) =
        (fun p => gain t * overlap p *
          ((skew p * (a + v/gain t*b) + overlap p * (v/gain t * Q.eval p)) -
          skew p * a) + skew p * a) := by
      funext p
      rw [r p]
      have c := (gains h).1
      field_simp
      ring
    rw [l]
    exact y

theorem universal (h : t ∈ Set.Ioo (0:ℝ) π) (k : ℕ) (w : Witness (2*k+4) P) :
    Available (layout t k).date (fun p => P.eval p) := by
  obtain ⟨b,Q,g,r⟩ := w.reduce (n:=2*k+2) (by omega)
  have l : (fun p => P.eval p) = (fun p => skew p*b + overlap p * (1*Q.eval p)) := by
    funext p
    rw [r p,one_mul]
  rw [l]
  exact recursive h k b 1 g

end ClockNetwork.PortRead

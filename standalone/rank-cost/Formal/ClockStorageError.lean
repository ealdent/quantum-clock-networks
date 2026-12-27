import Formal.ClockStorageQuestion

/-!
Pointwise probabilities for two complementary inputs control the
squared action error on a superposition, with no factor of two.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Storage
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]

open Selection Witness
variable {T : Operator X} (h : Effect T)
include h in
theorem cancel (u p : X → ℂ) :
    mean T (u-p) = mean T u - 2*(dot p (T u)).re + mean T p := by
  rw [mean,map_sub,dot_sub_r,dot_sub_l,dot_sub_l,
    h.herm u p,← dual p (T u)]
  simp only [Complex.sub_re,Complex.conj_re,mean]
  ring

include h in
theorem leftover (u p : X → ℂ) :
    weight (T u-p) ≤ weight p - mean T p + mean T (u-p) := by
  rw [diff,cancel h]
  linarith only [yes h u]

variable {P : Operator X} {r : Reference Y} {M : Operator (X × Y)} {ε : ℝ}
def defect (P : Operator X) (r : Reference Y) (M : Operator (X × Y)) (u : X → ℂ) :=
  M (product u r.state) - product (P u) r.state

theorem squared (b : Sharp P) (e : Effect M) (a : accurate P r M ε) (u : X → ℂ) :
    weight (defect P r M u) ≤ ε * weight u := by
  have l := (abs_le.mp (a (P u))).1
  rw [b.probability,b.twice] at l
  have t := (abs_le.mp (a (u-P u))).2
  rw [b.complement,sub_zero] at t
  refine (leftover e _ _).trans ?_
  rw [mass_product,r.normalized,mul_one,
    show product u r.state - product (P u) r.state = product (u-P u) r.state
      from (map_sub (Universal.tensor X r.state) _ _).symm]
  linarith only [l,t,congrArg (fun x => ε*x) (b.split u)]

end ClockNetwork.Storage

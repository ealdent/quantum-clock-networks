import Formal.ClockPortReadThree

/-!
Use an independent pair to choose between two sign readers with the same remaining ports. The joint effect is conservation respecting on every quadratic branch.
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

def extend (t : ℝ) (d : I → ℝ) : Fin 2 ⊕ I → ℝ := Sum.elim (two t) d

omit [Fintype I] in
theorem inputs (t p : ℝ) (d : I → ℝ) (a : ℝ) (W : Mat Lab) :
    state p (extend t d) a W =
      Sum.elim (state p (two t) a W) (state p d a W) ∧
    state p (-extend t d) a W =
      Sum.elim (state p (-two t) a W) (state p (-d) a W) := by
  constructor <;> funext i <;> cases i <;> rfl

theorem weighted (t : ℝ) (d : I → ℝ) (h : Available d f) (k : Available d g) :
    Available (extend t d) (fun p => gain t * overlap p * f p + (1-gain t*overlap p)*g p) := by
  obtain ⟨v,y,j⟩ := h
  obtain ⟨x,z,l⟩ := k
  refine ⟨min v x,lt_min y z,fun u q => ?_⟩
  obtain ⟨M,m,r⟩ := j u (le_min_iff.mp q).1
  obtain ⟨N,n,s⟩ := l u (le_min_iff.mp q).2
  obtain ⟨T,b,a⟩ := BatchRead.assemble allowed m n
  refine ⟨T,b,fun p e v W w => ?_⟩
  have o := inputs t p d v W
  rw [o.1,o.2,a _ _ (prepared e w _ _),a _ _ (prepared e w _ _),
    yes e w,reverse e w,(r p e v W w).1,(r p e v W w).2,(s p e v W w).1,(s p e v W w).2]
  constructor <;> ring

theorem branch (t : ℝ) (d : I → ℝ) (h : Available d f) (k : Available d g) :
    Available (extend t d) (fun p => gain t * overlap p * (f p - g p) + g p) := by
  have a : (fun p => gain t * overlap p * (f p - g p) + g p) =
      (fun p => gain t * overlap p * f p + (1-gain t*overlap p)*g p) := by
    funext p
    ring
  rw [a]
  exact weighted t d h k

end ClockNetwork.PortRead

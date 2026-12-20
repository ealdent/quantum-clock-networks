import Formal.ClockWalkClockPhysical

/-!
The quantifier over initial values makes intervention freedom independent of the chosen evaluation vertex. Reversibility supplies every such value.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FreeClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open UnitaryAverage (BasisChange)
open WalkProbe (Bit Qubit act Probe home Reduced)
open scoped Matrix ComplexConjugate
variable {V E D X : Type} {r x y : V} {a b : E} {u v : List E}
variable {F : E → D → D} {z : D} {M : E → Mat Bit} {n : ℕ}
variable {G : V → E → V → Prop}
open WalkClock


theorem joinWalk {p : V} (a : Walk G r x u) (b : Walk G x p v) : Walk G r p (v ++ u) := by
  induction b with
  | start => exact a
  | step _ e ih => exact ih.step e

theorem turn (s : Undirected G) (a : Walk G r x u) : Walk G x r u.reverse := by
  induction a with
  | start => exact .start
  | step _ g ih =>
    rw [List.reverse_cons]
    exact joinWalk (.step .start (s _ _ _ g)) ih

theorem reach (s : Undirected G) (c : Connected G r) (x : V) : Connected G x := by
  obtain ⟨u,a⟩ := c x
  intro y
  obtain ⟨v,b⟩ := c y
  exact ⟨_,joinWalk (turn s a) b⟩

theorem onto (f : ∀ i, Function.Involutive (F i)) (u : List E) :
    Function.Surjective (fun z => read F z u) := by
  induction u with
  | nil => exact fun z => ⟨z,rfl⟩
  | cons i u ih => exact (f i).surjective.comp ih

theorem reroot (a : Walk G r x u) (h : Free G r) : Free G x := by
  intro D F f z
  obtain ⟨w,d⟩ := onto f u z
  obtain ⟨s,b,g⟩ := h D F f w
  exact ⟨s,(follow g a).trans (b.symm ▸ d : read F (s r) u = z),g⟩

theorem at_every [Fintype E] (c : Connected G r) (h : Consistent G r) (x : V) :
    Consistent G x := by
  obtain ⟨u,w⟩ := c x
  obtain ⟨M,_,p⟩ := WalkProbe.available (E:=E) (k:=Fintype.card E) Nat.lt_two_pow_self.le
  exact necessary p (density (reroot w (sufficient c h) _ _ (involution p) _))

end ClockNetwork.FreeClock

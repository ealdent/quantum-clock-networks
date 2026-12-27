import Formal.ClockBlindStepMix
import Formal.ClockBlindStepPair

/-!
Prepending two ports lets a reader multiply the existing signal by the probability of a designated swap result, or ignore the pair altogether.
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

local instance (priority := 2000) : DecidableEq (Fin 2) := fun x y => Classical.propDecidable (x=y)
local instance (priority := 2000) : DecidableEq (Fin 2 ⊕ I) :=
  fun x y => Classical.propDecidable (x=y)

def put (i j : Fin 3) (d : I → Fin 3) := Sum.elim (pair i j) d

omit [Fintype I] in
theorem split (i j : Fin 3) (d : I → Fin 3) (p a t : ℝ) (W : Mat Lab) :
    state p (date (put i j d) t) a W =
      Sum.elim (state p (date (pair i j) t) a W) (state p (date d t) a W) ∧
    state p (-date (put i j d) t) a W =
      Sum.elim (state p (-date (pair i j) t) a W) (state p (-date d t) a W) := by
  constructor <;> funext h <;> cases h <;> rfl

theorem Signal.branch (h : Signal d f) (k : Signal d g) (i j : Fin 3) :
    Signal (put i j d) (fun t p => rate i j t p * (f t p - g t p) + g t p) := by
  obtain ⟨x,b,r⟩ := h
  obtain ⟨y,c,s⟩ := k
  refine ⟨min x y,lt_min b c,fun u q => ?_⟩
  obtain ⟨M,m,o⟩ := r u (le_min_iff.mp q).1
  obtain ⟨N,n,l⟩ := s u (le_min_iff.mp q).2
  obtain ⟨T,e,v⟩ := BatchRead.assemble PortRead.allowed m n
  refine ⟨T,e,fun t z p g a W w => ?_⟩
  obtain ⟨p₁,p₂⟩ := yes i j g w t a
  obtain ⟨r₁,r₂⟩ := o t z p g a W w
  obtain ⟨s₁,s₂⟩ := l t z p g a W w
  have b := split i j d p a t W
  rw [b.1,b.2,v _ _ (prepared g w _ _),v _ _ (prepared g w _ _),p₁,p₂,r₁,r₂,s₁,s₂]
  constructor <;> ring

theorem Signal.use (h : Signal d f) (i j : Fin 3) :
    Signal (put i j d) (fun t p => rate i j t p * f t p) :=
  (h.branch h.zero i j).agree (by intros;simp)

theorem Signal.skip (h : Signal d f) (i j : Fin 3) : Signal (put i j d) f :=
  (h.branch h i j).agree (by intros;simp)

end ClockNetwork.BlindStep

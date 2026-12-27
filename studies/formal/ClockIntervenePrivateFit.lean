import Formal.ClockIntervenePrivateScore
import Formal.ClockInterveneOnePair

/-! The stationary fit problem is unchanged when the two commands are made internally and only the unconditional joint response is compared. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Internal
open scoped Classical
variable {A B O : Type} {m : ℕ}
open Bridge
variable {X Z D : Type} [Fintype A] [Fintype B] [Fintype O]
variable (P Q : A → ℝ) (t : ℝ) (F : B → ℝ) (T : Detector (A × B) O)

def included (p : Question m → O → ℝ) (z : Question m × O) := portion m * p z.1 z.2

/-- Internal registers and all answers are part of the comparison.
The response is the actual meter channel followed by T. No register
connects to that channel or the answer measurement. -/
def accounts (p : Question m × O → ℝ) (k : ℕ) :=
  ∃ (X Z D : Type) (_ : Fintype X) (_ : Fintype Z) (_ : Fintype D)
    (E G : X → ℝ) (R : Z → ℝ) (s : Table (Question m × A × X × Z))
    (ρ : Table (A × X × Z)) (V : Send (X × Z) B D) (L : D → ℝ),
      Fintype.card Z ≤ k ∧ State s ∧ Fresh s ρ ∧
      Invariant (ignoreLabel (sumLaw (P + Q) (sumLaw (E + G) R))) s ∧
      Conserves (sumLaw (E + G) R) F L V ∧
      ∃ v : Isometry V, trial (earlier T v)
        (fun i => P i.1 + E i.2.1) (fun i => Q i.1 + G i.2.1) t s = p

theorem channel [Fintype X] [Fintype Z] [Fintype D] (E G : X → ℝ)
    {s : Table (Question m × A × X × Z)} {ρ : Table (A × X × Z)} (f : Fresh s ρ)
    {V : Send (X × Z) B D} (v : Isometry V) :
    trial (earlier T v) (fun i => P i.1 + E i.2.1) (fun i => Q i.1 + G i.2.1) t s =
    included (fun q => T.output (emit (Bridge.first P Q E G t ρ q) V)) := by
  funext ⟨q,o⟩
  rw [law _ _ _ _ f]
  exact congrArg (fun w : ℂ => portion m * w.re) (dual _ V (T.E o))

theorem equivalence [NeZero m] (p : Question m → O → ℝ) (k : ℕ) :
    accounts P Q t F T (included p) k ↔ fits P Q t F T p k := by
  constructor
  · rintro ⟨X,Z,D,a,b,c,E,G,R,s,ρ,V,L,u,y,f,h,w,v,e⟩
    have g := right_state y
    rw [reduction f] at g
    refine ⟨X,Z,D,a,b,c,E,G,R,ρ,V,L,u,g,source_fixed f h,v,w,?_⟩
    rw [channel P Q t T E G f v] at e
    intro q
    funext o
    exact mul_left_cancel₀ portion_pos.ne' (congrFun e (q,o))
  rintro ⟨X,Z,D,a,b,c,E,G,R,ρ,V,L,u,y,h,v,w,e⟩
  refine ⟨X,Z,D,a,b,c,E,G,R,prepare m false false ρ,ρ,V,L,u,(prepared_state _ _ y).1,
    fresh _ _ _ _,include_coins _ _ _ h,w,v,?_⟩
  rw [channel P Q t T E G (fresh _ _ _ _) v,funext e]
end Internal
end Decision

end ClockNetwork.Intervene.Visibility

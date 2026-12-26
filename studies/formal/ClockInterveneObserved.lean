import Formal.ClockInterveneSilent
import Formal.ClockInterveneApparatus

/-! A general handoff and any fixed isometric meter delivery induce a positive joint event with exactly the same aligned-setting statistics. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Harmonics
open scoped Classical
variable {A B C D M X Y Z : Type} {m : ℕ}
open Bridge
variable {O : Type} [Fintype O]
variable [Fintype A] [Fintype X] [Fintype Z] [Fintype B] [Fintype D]
variable (P Q : A → ℝ) (E G : X → ℝ) (R : Z → ℝ) (t : ℝ)

theorem pull_event {r : Table (A × X × Z)} (s : State r)
    (h : Invariant (sumLaw (P + Q) (sumLaw (E + G) R)) r)
    {V : Send (X × Z) B D} (v : Isometry V) (T : Detector (A × B) O) (y : O) :
    ∃ σ W : Table ((A × X) × Z), State σ ∧
      Invariant (sumLaw (fun x => sumLaw P E x + sumLaw Q G x) R) σ ∧
      Binary W ∧ ∀ l : ℕ, ∀ i : Fin l, chance (sumLaw P E) (sumLaw Q G) t σ W i.val =
        T.output (emit (Bridge.first P Q E G t r (i,i)) V) y := by
  let e := assoc A X Z
  let F := relabel e (Equiv.refl O) (earlier T v)
  have a : State (port e r) :=
    ⟨(Fintype.sum_equiv e _ _ (fun _ => rfl)).trans s.one,lift_pos s.gram e⟩
  have b : Binary (F.E y) := by simpa [Detector.event] using F.binary {y}
  refine ⟨_,_,a,globally P Q E G R h,b,?_⟩
  intro l i
  rw [chance,← common _ _ _ _ i]
  change F.output (expose (sumLaw P E) (sumLaw Q G) t (port e r) (i,i)) y = _
  unfold F
  rw [← reassociate,relabel_read]
  have g (u : Table (A × X × Z)) : port e.symm (port e u) = u := by
    funext x z
    simp [port]
  rw [g]
  exact congrArg Complex.re (dual _ V (T.E y))

def equipment (P Q : A → ℝ) (R : Z → ℝ) (t : ℝ) (F : B → ℝ) (T : Detector (A × B) O)
    (p : Question m → O → ℝ) :=
  ∃ (X D : Type) (_ : Fintype X) (_ : Fintype D)
    (E G : X → ℝ) (r : Table (A × X × Z)) (V : Send (X × Z) B D) (L : D → ℝ),
      State r ∧ Invariant (sumLaw (P + Q) (sumLaw (E + G) R)) r ∧
      Isometry V ∧ Conserves (sumLaw (E + G) R) F L V ∧
      ∀ q, T.output (emit (Bridge.first P Q E G t r q) V) = p q

theorem by_size (F : B → ℝ) (T : Detector (A × B) O) (p : Question m → O → ℝ) (k : ℕ) :
    fits P Q t F T p k ↔ ∃ (Z : Type) (_ : Fintype Z) (R : Z → ℝ),
      Fintype.card Z ≤ k ∧ equipment P Q R t F T p := by
  constructor
  · rintro ⟨X,Z,D,a,b,c,E,G,R,r,V,L,w,q⟩
    exact ⟨Z,b,R,w,X,D,a,c,E,G,r,V,L,q⟩
  rintro ⟨Z,b,R,w,X,D,a,c,E,G,r,V,L,q⟩
  exact ⟨X,Z,D,a,b,c,E,G,R,r,V,L,w,q⟩
end Harmonics
end Decision

end ClockNetwork.Intervene.Visibility

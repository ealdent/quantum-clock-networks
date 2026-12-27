import Formal.ClockIntervenePeriodic
import Formal.ClockIntervenePullEffect

/-! Allowing arbitrary stationary preparations on clocks, both controlled links and one uncontrolled system. The meter emitter sees the links and the uncontrolled register, with no access to the clocks. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Bridge
open scoped Classical
variable {A B C D M X Y Z : Type} {m : ℕ}
variable {O : Type}
variable (P Q : A → ℝ) (E G : X → ℝ) (R : Z → ℝ) (t : ℝ)

def first (r : Table (A × X × Z)) (q : Question m) :=
  drive (fun i => P i.1 + E i.2.1) (fun i => Q i.1 + G i.2.1) t q r

def assoc (A X Z : Type) := Equiv.prodAssoc A X Z

theorem reassociate (r : Table (A × X × Z)) (q : Question m) :
    port (assoc A X Z) (first P Q E G t r q) =
    expose (sumLaw P E) (sumLaw Q G) t (port (assoc A X Z) r) q := rfl

theorem globally {r : Table (A × X × Z)}
    (h : Invariant (sumLaw (P + Q) (sumLaw (E + G) R)) r) :
    Invariant (sumLaw (fun x => sumLaw P E x + sumLaw Q G x) R) (port (assoc A X Z) r) := by
  intro x y u
  refine h _ _ (fun e => u ?_)
  simp only [assoc,Equiv.prodAssoc_apply,sumLaw,Pi.add_apply] at e ⊢
  linarith

variable [Fintype A] [Fintype X] [Fintype Z] [Fintype B] [Fintype D] [Fintype O]

theorem bound {r : Table (A × X × Z)} (s : State r)
    (h : Invariant (sumLaw (P + Q) (sumLaw (E + G) R)) r)
    {V : Send (X × Z) B D} (v : Isometry V) (T : Detector (A × B) O)
    (p : Question m → O → ℝ) :
    score difference p (fun q => T.output (emit (first P Q E G t r q) V)) ≤
      capacity m (Fintype.card Z) := by
  let e := assoc A X Z
  let F := relabel e (Equiv.refl O) (earlier T v)
  have a : State (port e r) :=
    ⟨(Fintype.sum_equiv e _ _ (fun _ => rfl)).trans s.one,lift_pos s.gram e⟩
  have b := hidden_cap _ _ _ t a (globally P Q E G R h)
    (label := id) (fun _ _ z => by simp only [id_eq] at z; rw [z]) F p
  have eq (q : Question m) :
      T.output (emit (first P Q E G t r q) V) =
      F.output (expose (sumLaw P E) (sumLaw Q G) t (port e r) q) := by
    funext w
    change _ = (relabel _ _ _).output _ _
    rw [← reassociate,relabel_read]
    have g (u : Table (A × X × Z)) : port e.symm (port e u) = u := by
      funext i j
      simp [port]
    rw [g]
    exact congrArg Complex.re (dual _ V (T.E w)).symm
  simp_rw [eq]
  exact b

/-- The lower bound permits two commuting controls on the retained
memory. Ordinary separate links with additive energies are a special case.
The upper bound below uses just one link and an idle second arm. -/
def fits (F : B → ℝ) (T : Detector (A × B) O)
    (p : Question m → O → ℝ) (k : ℕ) :=
  ∃ (X Z D : Type) (_ : Fintype X) (_ : Fintype Z) (_ : Fintype D)
    (E G : X → ℝ) (R : Z → ℝ) (r : Table (A × X × Z)) (V : Send (X × Z) B D) (L : D → ℝ),
      Fintype.card Z ≤ k ∧ State r ∧ Invariant (sumLaw (P + Q) (sumLaw (E + G) R)) r ∧
      Isometry V ∧ Conserves (sumLaw (E + G) R) F L V ∧
      ∀ q, T.output (emit (first P Q E G t r q) V) = p q
end Bridge
end Decision

end ClockNetwork.Intervene.Visibility

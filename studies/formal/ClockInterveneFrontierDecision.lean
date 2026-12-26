import Formal.ClockInterveneFrontierThreshold

/-! A genuine minimax comparison. The experiment designer may choose both ordered spectra and the most general admissible decision. A definite basis preparation already supplies a worst-case lower bound. Matching ladders and the fixed local measurement attain it. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Frontier
open Decision Decision.Internal
open scoped Classical
variable {A B X Y I J : Type}
variable {a b n : ℕ}

def lossAgainst [Fintype X] (f : Table (Duo X) → ℝ) (R : Table (Duo X)) :=
  (1 - f (signal X) + f R)/2

def policy (a b : ℕ) (α : ℝ) (R : Table (Duo (Cell a b))) :=
  (weight R (test (ladder a b) α)).re

theorem reliable (a b n : ℕ) {R : Table (Duo (Cell a b))}
    (s : allowed (step a) (step b) R) :
    lossAgainst (policy a b (inverse n)) R ≤ risk (ladder a b) (inverse n) := by
  have t := guarantee (increasing a).injective (increasing b).injective (inv_pos n).le _ s
  unfold lossAgainst risk policy
  rw [attains]
  exact div_le_div_of_nonneg_right (add_le_add_left t _) (by norm_num)

theorem limit {h : Fin a → ℝ} {k : Fin b → ℝ} (p : StrictMono h) (q : StrictMono k)
    (r : selected a b n) {f : Table (Duo (Cell a b)) → ℝ}
    (u : process (first (sumLaw h k)) f) :
    ∃ x, allowed h k (diagAt x) ∧
      risk (ladder a b) (inverse n) ≤ lossAgainst f (diagAt x) := by
  obtain ⟨E,e,g,y⟩ := u
  haveI : Nonempty (Fin a) := ⟨⟨n,r.1⟩⟩
  haveI : Nonempty (Fin b) := ⟨⟨n,r.2.1⟩⟩
  obtain ⟨x,_,v⟩ := exists_max_image (univ : Finset (Duo (Cell a b)))
    (fun i => (E i i).re) univ_nonempty
  let α := (E x x).re
  have t : diagonalLimit α E := fun i => v i (mem_univ _)
  have z : f (signal (Cell a b)) ≤ curve (ladder a b) α := by
    rw [← y,g]
    exact (upper _ e t).trans (dominates p q (PairTest.diagonal _ e.yes x))
  have c : f (diagAt x) = α := by rw [g]; simp [weight,diagAt,ite_and,α]
  refine ⟨x,?_,(best r α).trans ?_⟩
  · convert point h k x using 1
    funext i j
    unfold diagAt
    split_ifs <;> rfl
  rw [lossAgainst,c,risk]
  linarith

theorem design (a b : ℕ) (p : 0 < a) (q : 0 < b) :
    ∃ n, selected a b n ∧
    (∀ R, allowed (step a) (step b) R →
      lossAgainst (policy a b (inverse n)) R ≤ risk (ladder a b) (inverse n)) ∧
    ∀ (h : Fin a → ℝ) (k : Fin b → ℝ), StrictMono h → StrictMono k →
    ∀ f, process (first (sumLaw h k)) f →
      ∃ R, allowed h k R ∧ risk (ladder a b) (inverse n) ≤ lossAgainst f R := by
  obtain ⟨n,d⟩ := exists_cutoff a b p q
  refine ⟨n,d,fun R s => reliable a b n s,?_⟩
  intro h k x y f u
  obtain ⟨i,t,l⟩ := limit x y d u
  exact ⟨_,t,l⟩
end Frontier

end ClockNetwork.Intervene.Visibility

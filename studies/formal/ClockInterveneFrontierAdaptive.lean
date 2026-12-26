import Formal.ClockInterveneFrontierOptimal

/-! The same ceiling applies to adaptive internal experiments. Energy may be exchanged between sites. The process as a whole must respect total-energy deletion on the specified input, and count every trial. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Frontier
open Decision Decision.Internal
open scoped Classical
variable {A B X Y I J : Type}
variable [Fintype X] [Fintype I]
variable {f : Policy X I} {E : List I → Table X}

/-- A sufficient condition for the whole event to be insensitive to the common time origin. -/
theorem same (G : X → ℝ) (c : ∀ pre o, Respects G (f pre o))
    (t : ∀ pre, Invariant G (E pre)) (n : ℕ) (pre : List I) (R : Table X) :
    Menu.run f E n pre (cut G R) = Menu.run f E n pre R := by
  induction n generalizing pre R with
  | zero => exact invariant_read (t pre) R
  | succ n ih =>
    rw [Menu.run,Menu.run]
    exact sum_congr rfl fun o _ => by rw [c,ih]

variable [Fintype A] [Fintype B] {h : A → ℝ} {k : B → ℝ} {α : ℝ}

def process (G : X → ℝ) (p : Table X → ℝ) : Prop :=
  ∃ F, Binary F ∧ (∀ R, p R = (weight R F).re) ∧ ∀ R, p (cut G R) = p R

theorem realizable {G : X → ℝ} (c : ∀ pre o, Respects G (f pre o))
    (g : ∀ pre, Menu.instrument (f pre)) (e : ∀ pre, Binary (E pre))
    (t : ∀ pre, Invariant G (E pre)) (n : ℕ) :
    process G (fun R => (Menu.run f E n [] R).re) := by
  obtain ⟨F,u,z⟩ := Menu.reduce g e n []
  exact ⟨F,u,fun R => congrArg Complex.re (z R),fun R => congrArg Complex.re (same G c t n [] R)⟩

theorem process_bound {p : Table (Joint A B) → ℝ}
    (z : process (first (sumLaw h k)) p)
    (a : ∀ R, allowed h k R → p R ≤ α) : p (signal (A × B)) ≤ curve (sumLaw h k) α := by
  obtain ⟨F,e,t,b⟩ := z
  have u : controls h k α F := fun R s => (t R).symm.le.trans (a R s)
  rw [← b,t]
  exact upper _ e (pointwise u)

theorem adaptive {f : Policy (Joint A B) I} {E : List I → Table (Joint A B)}
    (c : ∀ pre o, Respects (first (sumLaw h k)) (f pre o))
    (g : ∀ pre, Menu.instrument (f pre)) (e : ∀ pre, Binary (E pre))
    (t : ∀ pre, Invariant (first (sumLaw h k)) (E pre)) (n : ℕ)
    (a : ∀ R, allowed h k R → (Menu.run f E n [] R).re ≤ α) :
    (Menu.run f E n [] (signal (A × B))).re ≤ curve (sumLaw h k) α :=
  process_bound (realizable c g e t n) a

theorem comparison (p : Function.Injective h) (q : Function.Injective k) (b : 0 ≤ α) :
    let G := sumLaw h k
    ∃ E, Binary E ∧ Menu.accessible G G E ∧ controls h k α E ∧
      (weight (signal (A × B)) E).re = curve G α ∧
      ∀ v, process (first G) v → (∀ R, allowed h k R → v R ≤ α) →
        v (signal (A × B)) ≤ (weight (signal (A × B)) E).re := by
  refine ⟨test _ _,physical_test _ _ b,accessible _ _,guarantee p q b,attains _ _,?_⟩
  intro v z c
  rw [attains]
  exact process_bound z c
end Frontier

end ClockNetwork.Intervene.Visibility

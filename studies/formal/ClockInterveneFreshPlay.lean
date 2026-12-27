import Formal.ClockInterveneFreshLocal
import Formal.ClockIntervenePlusClick

/-! Use every local outcome. The stationary and honest predictions coincide with those using independent external questions. The two settings themselves need only be read at the end. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Internal
open scoped Classical
variable {A B O : Type} {m : ℕ}
namespace Renew
open Bridge
variable {I J D L : Type}
variable [Fintype A] [Fintype O]
variable (T : Detector A O) (H K : A → ℝ) (t : ℝ)
def play (R : Table (Question m × A)) := trial T H K t (run (pair m) R)

variable [NeZero m]

theorem formula (R : Table (Question m × A)) (q : Question m) (o : O) :
    play T H K t R (q,o) = portion m * T.output (drive H K t q (right R)) o :=
  Internal.law T H K t (fresh_commands (settles m) R) q o

theorem equivalent (R : Table (Question m × A)) (l r : Bool) :
    play T H K t R = trial T H K t (prepare m l r (right R)) := by
  funext ⟨q,o⟩
  rw [formula,Internal.law T H K t (fresh _ _ _ _)]

theorem initial (ρ : Table A) (l r : Bool) :
    play T H K t (prepare m l r ρ) = trial T H K t (prepare m l r ρ) := by
  rw [equivalent _ _ _ _ _ l r,reduction (fresh _ _ _ _)]

theorem stationary_score {R : Table (Question m × A)} (s : State R)
    (v : Invariant (ignoreLabel (fun x => H x + K x)) R) (model : Question m → O → ℝ) :
    pass model (play T H K t R) ≤ ceiling m :=
  cap T H K t (fresh_commands (settles m) R) (state s (physical (settles m)))
    (stationary (H := fun x => H x + K x) v _) model

theorem with_hidden [Fintype B] [Fintype L]
    (F : Detector (A × B) O) (E : B → ℝ) {R : Table (Question m × A × B)}
    (s : State R) (v : Invariant (ignoreLabel (sumLaw (fun x => H x + K x) E)) R)
    {tag : B → L} (a : sameWave E t tag) (model : Question m → O → ℝ) :
    pass model (play F (fun x => H x.1) (fun x => K x.1) t R) ≤ capacity m (Fintype.card L) :=
  outside_cap F H K E t (fresh_commands (settles m) R)
    (state s (physical (settles m))) (stationary (H := sumLaw (fun x => H x + K x) E) v _) a model

theorem honest {R : Table (Question m × A)} (ρ : Table A) (r : right R = ρ)
    (model : Question m → O → ℝ) :
    pass model (play T H K t R) =
      score difference model (fun q => T.output (drive H K t q ρ)) := by
  rw [equivalent _ _ _ _ _ false false,r,as_score T H K t (fresh _ _ _ _)]

/-- If prior correlations with the unturned meter are permitted, one
stationary state on exactly the same space accounts for every test. -/
theorem unrestricted (H₀ : A → ℝ) {R : Table (Question m × A)} (s : State R) :
    ∃ S : Table (Question m × A), State S ∧ Invariant (ignoreLabel H₀) S ∧
    ∀ (H K : A → ℝ) (t : ℝ) (O : Type) (_ : Fintype O) (T : Detector A O),
      Bridge.conserving H₀ T → play T H K t S = play T H K t R := by
  obtain ⟨σ,p,y,z⟩ := simultaneous H₀ (right_state s)
  refine ⟨prepare m false false σ,(prepared_state _ _ p).1,include_coins _ _ _ y,?_⟩
  intro H K t O _ T b
  rw [initial,z m false false H K t O _ T b,equivalent _ _ _ _ R false false]
end Renew
end Internal
end Decision

end ClockNetwork.Intervene.Visibility

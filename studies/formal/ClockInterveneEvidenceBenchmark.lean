import Formal.ClockInterveneEvidenceBudget

/-! Fixed-power discrimination with at most N independent Bell clock pairs. A stationary competitor may replace the entire handoff and coordinate every answer. Even a competitor keeping the actual hardware enforces the lower bound. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Evidence
open scoped Classical
open Internal Filter
variable {A B L X : Type} {m n : ℕ}
open Renew Bridge
variable {O : Type}

def tally [Fintype A] [Fintype O] (W : Finset (Question m × O))
    (D : Detector A O) (H K : A → ℝ) (t : ℝ) (R : Table (Question m × A)) :=
  ∑ z ∈ W, play D H K t R z

def sound [Fintype O] (W : Finset (Question m × O)) (t f : ℝ) :=
  ∀ {A : Type} [Fintype A], ∀ (H K : A → ℝ) (S : Table (Question m × A)),
    State S → Invariant (ignoreLabel (fun x => H x + K x)) S →
    ∀ D : Detector A O, tally W D H K t S ≤ f

/-- The alternative below is a product, with the same clocks, meters,
control operation, score and readout on both sides. It does not require
the larger freedom offered by the definition of soundness. -/
theorem same_hardware [Fintype X] [Nonempty X] [DecidableEq X] [Fintype B] [Fintype O] [NeZero m]
    {τ : Table B} (s : State τ) {F : B → ℝ} (D : Detector ((X → Pair) × B) O)
    (g : Bridge.conserving (sumLaw (clockEnergy X) F) D) (t : ℝ)
    {M : Table (Question m × (X → Pair) × B)}
    (a : right M = tensor (series X bell) τ) (W : Finset (Question m × O)) :
    let H := fun x : (X → Pair) × B => energySum X (Bridge.west bellLaw) x.1
    let K := fun x : (X → Pair) × B => energySum X (Bridge.east bellLaw) x.1
    ∃ V, State V ∧ Invariant (ignoreLabel (fun x => H x + K x)) V ∧
      Independent (right V) ∧ Invariant (sumLaw (clockEnergy X) F) (right V) ∧
      tally W D H K t M ≤ 4 * Real.sqrt (Fintype.card X) * tally W D H K t V := by
  obtain ⟨S,y,v,u,w,r,h⟩ := bell_trials X s F
  have e : Invariant (fun x : (X → Pair) × B => clockEnergy X x.1) (tensor S (cut F τ)) := by
    intro i j ne
    simp only [tensor,withProgram,v i.1 j.1 ne,zero_mul]
  refine ⟨prepare m true true (tensor S (cut F τ)),(prepared_state _ _ (tensor_state y u)).1,
    include_coins _ _ _ e,?_,?_,h m O D g t M a W⟩
  · rw [reduction (fresh _ _ _ _)]
    exact r
  rw [reduction (fresh _ _ _ _)]
  exact tensor_fixed v w

/-- The true source may have arbitrary independent meters. The protocol
defines one fixed accepting set, with all failures included. -/
def attainable (N : ℕ) (p f : ℝ) :=
  ∃ (X B O : Type) (_ : Fintype X) (_ : Nonempty X) (_ : DecidableEq X) (_ : Fintype B) (_ : Fintype O)
    (m : ℕ) (_ : NeZero m) (t : ℝ) (F : B → ℝ) (τ : Table B)
    (R : Table (Question m × (X → Pair) × B)) (D : Detector ((X → Pair) × B) O)
    (W : Finset (Question m × O)),
    Fintype.card X ≤ N ∧ State τ ∧ State R ∧ right R = tensor (series X bell) τ ∧
    Bridge.conserving (sumLaw (clockEnergy X) F) D ∧
    p ≤ tally W D (fun x => energySum X (Bridge.west bellLaw) x.1)
      (fun x => energySum X (Bridge.east bellLaw) x.1) t R ∧ sound W t f

theorem converse {N : ℕ} {p f : ℝ} (a : attainable N p f) (h : 0 ≤ f) :
    p ≤ 4 * Real.sqrt N * f := by
  obtain ⟨X,B,O,_,_,_,_,_,m,_,t,F,τ,R,D,W,k,s,_,r,d,l,v⟩ := a
  obtain ⟨V,z,w,_,_,b⟩ := same_hardware s D d t r W
  exact (l.trans b).trans ((mul_le_mul_of_nonneg_left (v _ _ V z w D) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by exact_mod_cast k)) (by norm_num)) h))
end Evidence
end Decision

end ClockNetwork.Intervene.Visibility

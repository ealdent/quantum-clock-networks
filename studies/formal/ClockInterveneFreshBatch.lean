import Formal.ClockInterveneFreshCosts
import Formal.ClockInterveneBellCost

/-! Realize the repeated test using only internal labels. Both alternative error probabilities can be arbitrarily small even with a fixed bound on the number of outside phases. -/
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
variable {C : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
variable (J₀ : Laws A B C D) {ρ : Table (A × B)} {τ : Table (C × D)}

abbrev Samples (A B C D : Type) (n : ℕ) :=
  (Places n → A × B) × (Places n → C × D)

def collected (t : ℝ) (T : Schedule J₀) (n : ℕ) (R : Table (Question m × Samples A B C D n)) :=
  play (scheduled J₀ T n)
    (fun x => energySum (Places n) (west J₀) x.1)
    (fun x => energySum (Places n) (east J₀) x.1) t R

theorem honest_law [NeZero m] (s : State ρ) (u : State τ) (t : ℝ) (T : Schedule J₀) (n : ℕ)
    {R : Table (Question m × Samples A B C D n)}
    (p : right R = tensor (series (Places n) ρ) (series (Places n) τ)) :
    collected J₀ t T n R = included (predicted J₀ ρ τ t T m n) := by
  have h : Bridge.law (energySum (Places n) (west J₀)) (energySum (Places n) (east J₀))
      (scheduled J₀ T n) (series (Places n) ρ) (series (Places n) τ) t (m := m) =
      predicted J₀ ρ τ t T m n := funext (actual J₀ s u t T n)
  rw [collected,equivalent _ _ _ _ R false false,p,Internal.product,h]

theorem included_score [Fintype O] (model : Question m → O → ℝ) :
    pass model (included model) = score difference model model := by
  rw [pass,Fintype.sum_prod_type,score,div_eq_inv_mul]
  simp only [included,portion,hit,mul_sum,mul_ite,mul_zero]

/-- No assumption of independence of the two initial switch registers,
or of the switches from the device. The model is a fixed local comparison
on independent clock and meter banks. -/
theorem decisive (s : State ρ) (u : State τ) (w : J₀.active ρ τ) (k : ℕ)
    {ε : ℝ} (e : 0 < ε) :
    ∃ (m n : ℕ) (t : ℝ) (T : Schedule J₀), 1 < m ∧ 0 < n ∧
      let model := predicted J₀ ρ τ t T m n
      let r := tensor (series (Places n) ρ) (series (Places n) τ)
      (∃ R : Table (Question m × Samples A B C D n), State R ∧ right R = r) ∧
      (∀ R : Table (Question m × Samples A B C D n), State R → right R = r →
        1 - ε < pass model (collected J₀ t T n R)) ∧
      ∀ {X Y L : Type} [Fintype X] [Fintype Y] [Fintype L],
      ∀ (H K : X → ℝ) (E : Y → ℝ) (S : Table (Question m × X × Y)) (label : Y → L),
      State S → Invariant (ignoreLabel (sumLaw (fun x => H x + K x) E)) S →
      sameWave E t label → Fintype.card L ≤ k →
      ∀ F : Detector (X × Y) (Fin n → Sheet),
        pass model (play F (fun x => H x.1) (fun x => K x.1) t S) < ε := by
  obtain ⟨m,n,t,T,a,b,p,h⟩ := bounded_outside J₀ s u w k e
  letI : NeZero m := ⟨by omega⟩
  have z := tensor_state (series_state (Places n) s) (series_state (Places n) u)
  refine ⟨m,n,t,T,a,b,⟨prepare m true true _,(prepared_state _ _ z).1,reduction (fresh _ _ _ _)⟩,?_,?_⟩
  · intro R _ g
    rw [honest_law J₀ s u _ _ _ g,included_score]
    exact p
  intro X Y L _ _ _ H K E S label i j y l F
  have f : Invariant (sumLaw (fun x => H x + K x) E) (right S) :=
    fun x y ne => sum_eq_zero fun q _ => j (q,x) (q,y) ne
  rw [honest _ _ _ _ (right S) rfl]
  exact h H K E (right S) label (right_state i) f y l F
end Renew
end Internal
end Decision

end ClockNetwork.Intervene.Visibility

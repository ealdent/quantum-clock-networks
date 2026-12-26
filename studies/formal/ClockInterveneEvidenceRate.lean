import Formal.ClockInterveneEvidenceNearest
import Formal.ClockInterveneEvidenceTrials

/-! Finite sample and false-positive guarantees for the same local apparatus and the same switch measurements. The two private labels stay fixed throughout the bank. -/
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
variable {C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
variable (J : Laws A B C D) {ρ : Table (A × B)} {τ : Table (C × D)}
variable {x y : Lab A B C D}

def rule (J : Laws A B C D) (ρ : Table (A × B)) (τ : Table (C × D))
    (x y : Lab A B C D) (m n : ℕ) : Question m → (Fin n → Sheet) → ℝ :=
  nearest (center J ρ τ x y)

theorem target (s : State ρ) (u : State τ) (v : J.transition ρ τ x y) :
    ∃ T : Schedule J, ∀ m n : ℕ, 0 < m → 0 < n →
      1 - (m:ℝ)^2/(8*n*(strength ρ τ x y)^2) ≤
        score difference (rule J ρ τ x y m n) (predicted J ρ τ (step m (gap J x y)) T m n) := by
  have g : x ≠ y := fun h => v.2.1 (by rw [h])
  obtain ⟨T,w⟩ := bank g v.1.1 v.1.2
  refine ⟨T,?_⟩
  intro m n e a
  letI : NeZero m := ⟨e.ne'⟩
  have b := visible J v
  have p : 0 < (m:ℝ) := by exact_mod_cast e
  have l : 0 < (n:ℝ) := by exact_mod_cast a
  let d := 2 * strength ρ τ x y / m
  have h : 0 < d := by unfold d; positivity
  have f : separatedBy (m := m) (center J ρ τ x y) d := by
    intro q r y₀ z
    refine le_trans ?_ (spacing J v y₀ z)
    unfold d
    exact le_of_eq (by ring)
  have c : (m:ℝ)^2/(8*n*(strength ρ τ x y)^2) = 1/(2*n*d^2) := by
    unfold d
    field_simp
    ring
  rw [c]
  exact per_bank h a f (p := roundLaw J ρ τ (step m (gap J x y)) T)
    (fun _ => answers_ok T (Decision.normalized J s u _ _))
    (fun _ => w (Decision.normalized J s u _ _))

theorem raw_score {O : Type} [Fintype O] (r p : Question m → O → ℝ) :
    pass r (included p) = score difference r p := by
  rw [pass,Fintype.sum_prod_type,score,div_eq_inv_mul]
  simp only [included,portion,hit,mul_sum,mul_ite,mul_zero]

theorem local_rate (s : State ρ) (u : State τ) (v : J.transition ρ τ x y) :
    ∃ T : Schedule J, ∀ m n : ℕ, 0 < m → 0 < n →
      let t := step m (gap J x y)
      let scoreRule := rule J ρ τ x y m n
      (∀ M : Table (Question m × Samples A B C D n),
        right M = tensor (series (Places n) ρ) (series (Places n) τ) →
        1 - (m:ℝ)^2/(8*n*(strength ρ τ x y)^2) ≤ pass scoreRule (collected J t T n M)) ∧
      ∀ {X : Type} [Fintype X], ∀ (H K : X → ℝ) (S : Table (Question m × X)),
        State S → Invariant (ignoreLabel (fun x => H x + K x)) S →
        ∀ F : Detector X (Fin n → Sheet), pass scoreRule (play F H K t S) ≤ ceiling m := by
  obtain ⟨T,k⟩ := target J s u v
  refine ⟨T,?_⟩
  intro m n a b
  letI : NeZero m := ⟨a.ne'⟩
  constructor
  · intro M y₀
    rw [honest_law J s u _ _ _ y₀,raw_score]
    exact k m n a b
  intro X _ H K S r z F
  exact Renew.stationary_score F H K _ r z _
end Evidence
end Decision

end ClockNetwork.Intervene.Visibility

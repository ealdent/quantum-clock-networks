import Formal.ClockIntervenePlusRate

/-! Keep a separate failure outcome, with no readout sent to the meter device. The entire success branch comes from a fresh input at its actual probability. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Internal
open scoped Classical
variable {A B O : Type} {m : ℕ}
namespace Filter
open scoped Classical
variable {I : Type}
variable [Fintype A] [Fintype O]

def withFailure (x : ℝ) (p : A → ℝ) : Option A → ℝ
  | none => 1-x
  | some i => x * p i

theorem normalized {x : ℝ} (a : 0 ≤ x ∧ x ≤ 1) {p : A → ℝ} (h : Prob p) :
    Prob (withFailure x p) := by
  constructor
  · rintro (_|i)
    · exact sub_nonneg.mpr a.2
    exact mul_nonneg a.1 (h.pos i)
  rw [Fintype.sum_option]
  simp only [withFailure,← mul_sum,h.total]
  ring

variable (T : Detector A O) (H K : A → ℝ) (t : ℝ)

def result (R : Table (Question m × A)) : Option (Question m × O) → ℝ
  | none => 1-rate R
  | some z => trial T H K t (applyBoth R) z

theorem scale {R S : Table (Question m × A)} {x : ℝ}
    (h : ∀ i j, R i j = (x:ℂ)*S i j) (z : Question m × O) :
    trial T H K t R z = x * trial T H K t S z := by
  simp only [trial,Detector.output,weight,applyGate,Pulse.kick,h]
  have e (v : ℂ) : x * v.re = ((x:ℂ)*v).re := by simp [Complex.mul_re]
  rw [e]
  congr 1
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem decompose {R : Table (Question m × A)} (s : State R) :
    ∃ σ : Table A, State σ ∧ (∀ L : A → ℝ, Invariant (ignoreLabel L) R → Invariant L σ) ∧
    result T H K t R =
      withFailure (rate R) (trial T H K t (prepare m false false σ)) := by
  obtain ⟨σ,a,b,c⟩ := clean s
  refine ⟨σ,a,b,?_⟩
  funext z
  cases z with
  | none => rfl
  | some v => exact scale T H K t c v

theorem valid_result [NeZero m] {R : Table (Question m × A)} (s : State R) :
    Prob (result T H K t R) := by
  obtain ⟨σ,a,_,c⟩ := decompose T H K t s
  rw [c]
  exact normalized (interval s) ((report T m).valid
    (Internal.valid _ _ _ (prepared_state _ _ a).1))

theorem ideal [NeZero m] {ρ : Table A} (s : State ρ) :
    result T H K t (prepare m false false ρ) =
      withFailure 1 (trial T H K t (prepare m false false ρ)) := by
  funext z
  cases z <;> simp [result,withFailure,always s,two_tests,retained]

def successes (model : Question m → O → ℝ) (p : Option (Question m × O) → ℝ) :=
  ∑ z, if wins difference model z.1 z.2 then p (some z) else 0

theorem payoff (model : Question m → O → ℝ) (x : ℝ) (p : Question m × O → ℝ) :
    successes model (withFailure x p) = x * pass model p := by
  simp only [successes,pass,withFailure,mul_sum,mul_ite,mul_zero]

theorem protected_score [NeZero m] {R : Table (Question m × A)} (s : State R)
    (v : Invariant (ignoreLabel (fun x => H x + K x)) R) (model : Question m → O → ℝ) :
    successes model (result T H K t R) ≤ rate R * ceiling m := by
  obtain ⟨σ,a,b,c⟩ := decompose T H K t s
  rw [c,payoff]
  apply mul_le_mul_of_nonneg_left _ (interval s).1
  exact cap T H K t (fresh _ _ _ _) (prepared_state _ _ a).1 (include_coins _ _ _ (b _ v)) _

theorem protected_outside [NeZero m] [Fintype B] {J : Type} [Fintype J]
    (D : Detector (A × B) O) (E : B → ℝ) {R : Table (Question m × A × B)}
    (s : State R) (v : Invariant (ignoreLabel (sumLaw (fun x => H x + K x) E)) R)
    {tag : B → J} (a : sameWave E t tag) (model : Question m → O → ℝ) :
    successes model (result D (fun x => H x.1) (fun x => K x.1) t R) ≤
      rate R * capacity m (Fintype.card J) := by
  obtain ⟨σ,y,b,c⟩ := decompose D (fun x => H x.1) (fun x => K x.1) t s
  rw [c,payoff]
  apply mul_le_mul_of_nonneg_left _ (interval s).1
  exact outside_cap D H K E t (fresh _ _ _ _) (prepared_state _ _ y).1
    (include_coins _ _ _ (b _ v)) a _

end Filter
end Internal
end Decision

end ClockNetwork.Intervene.Visibility

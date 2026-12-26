import Formal.ClockInterveneAuditEvent

/-! Two tests on separate trials with a common preparation. Neither test needs a flag register. The choice between them has to be independent of the source. -/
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
variable [Fintype A] [Fintype O] [NeZero m]
variable (T : Detector A O) (H K : A → ℝ) (t : ℝ)

theorem audit {R : Table (Question m × A)} (s : State R)
    (v : Invariant (ignoreLabel (fun x => H x + K x)) R) (model : Question m → O → ℝ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (c : ceiling m ≤ a*b) :
    (1+b) * pass model (trial T H K t R) + (1+a) * rate R ≤ (1+a)*(1+b) := by
  rw [← win_weight]
  apply trade s (win_allowed T H K t model) ha hb
  rw [kept_weight]
  exact (protected_score T H K t s v model).trans (mul_le_mul_of_nonneg_left c (interval s).1)

theorem audit_outside [Fintype B] {J : Type} [Fintype J]
    (D : Detector (A × B) O) (E : B → ℝ) {R : Table (Question m × A × B)}
    (s : State R) (v : Invariant (ignoreLabel (sumLaw (fun x => H x + K x) E)) R)
    {tag : B → J} (g : sameWave E t tag) (model : Question m → O → ℝ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (c : capacity m (Fintype.card J) ≤ a*b) :
    (1+b) * pass model (trial D (fun x => H x.1) (fun x => K x.1) t R) +
      (1+a) * rate R ≤ (1+a)*(1+b) := by
  rw [← win_weight]
  apply trade s (win_allowed _ _ _ _ _) ha hb
  rw [kept_weight]
  exact (protected_outside H K t D E s v g model).trans
    (mul_le_mul_of_nonneg_left c (interval s).1)

theorem ceiling_positive (m : ℕ) [NeZero m] : 0 < ceiling m := by
  have x : 0 < m+m-1 := by have := NeZero.pos m; omega
  have p : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
  exact div_pos (Nat.cast_pos.mpr x) (mul_pos p p)

theorem toss {R : Table (Question m × A)} (s : State R)
    (v : Invariant (ignoreLabel (fun x => H x + K x)) R) (model : Question m → O → ℝ) :
    (pass model (trial T H K t R) + rate R) / 2 ≤ (1 + Real.sqrt (ceiling m)) / 2 := by
  have a := Real.sqrt_pos.mpr (ceiling_positive m)
  have g := audit T H K t s v model a a.le (Real.mul_self_sqrt (ceiling_positive m).le).ge
  rw [← mul_add] at g
  exact div_le_div_of_nonneg_right (le_of_mul_le_mul_left g (by positivity)) (by norm_num)

theorem eight {R : Table (Question 8 × A)} (s : State R)
    (v : Invariant (ignoreLabel (fun x => H x + K x)) R) (model : Question 8 → O → ℝ) :
    (pass model (trial T H K t R) + rate R) / 2 < 7421/10000 := by
  have h := toss T H K t s v model
  have g := Real.sq_sqrt (ceiling_positive 8).le
  norm_num [ceiling] at h g
  nlinarith
end Filter
end Internal
end Decision

end ClockNetwork.Intervene.Visibility

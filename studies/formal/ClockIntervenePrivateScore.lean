import Formal.ClockIntervenePrivateRead
import Formal.ClockInterveneUnseen

/-! When all command inputs are internal, score the unconditional joint record. Uniform command marginal probabilities follow from the source assumption. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Internal
open scoped Classical
variable {A B O : Type} {m : ℕ}
variable [Fintype A] [Fintype O]

omit [Fintype A] in
theorem reduction [NeZero m] {R : Table (Question m × A)} {ρ : Table A}
    (f : Fresh R ρ) : right R = ρ := by
  have u : (Fintype.card (Question m):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  funext i j
  change (∑ q, block R q i j) = _
  simp only [f _ i j,sum_const,card_univ,nsmul_eq_mul,portion,ofReal_inv,ofReal_natCast,
    ← mul_assoc,mul_inv_cancel₀ u,one_mul]

def pass (model : Question m → O → ℝ) (p : Question m × O → ℝ) :=
  ∑ z, if wins difference model z.1 z.2 then p z else 0

theorem as_score (T : Detector A O) (H K : A → ℝ) (t : ℝ)
    {R : Table (Question m × A)} {ρ : Table A} (f : Fresh R ρ)
    (model : Question m → O → ℝ) :
    pass model (trial T H K t R) =
      score difference model (fun q => T.output (drive H K t q ρ)) := by
  rw [pass,Fintype.sum_prod_type,score,div_eq_inv_mul]
  simp only [law T H K t f,portion,hit,mul_sum,mul_ite,mul_zero]

theorem cap [NeZero m] (T : Detector A O) (H K : A → ℝ) (t : ℝ)
    {R : Table (Question m × A)} {ρ : Table A} (f : Fresh R ρ) (s : State R)
    (h : Invariant (ignoreLabel (fun x => H x + K x)) R)
    (model : Question m → O → ℝ) :
    pass model (trial T H K t R) ≤ ceiling m := by
  have r := right_state s
  rw [reduction f] at r
  rw [as_score T H K t f]
  exact stationary_cap _ _ _ _ (source_fixed f h) _ (fun q => T.valid (valid_drive r _ _ _ q))

theorem outside_cap [NeZero m] [Fintype B] {L : Type} [Fintype L]
    (T : Detector (A × B) O) (H K : A → ℝ) (E : B → ℝ) (t : ℝ)
    {R : Table (Question m × A × B)} {ρ : Table (A × B)} (f : Fresh R ρ)
    (s : State R) (h : Invariant (ignoreLabel (sumLaw (fun x => H x + K x) E)) R)
    {label : B → L} (a : sameWave E t label) (model : Question m → O → ℝ) :
    pass model (trial T (fun x => H x.1) (fun x => K x.1) t R) ≤
      capacity m (Fintype.card L) := by
  have r := right_state s
  rw [reduction f] at r
  rw [as_score _ _ _ _ f]
  exact hidden_cap H K E t r (source_fixed f h) a T model
end Internal
end Decision

end ClockNetwork.Intervene.Visibility

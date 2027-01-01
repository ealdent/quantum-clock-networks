import NormalResolveGrid
import NormalWeakSequence

/-! # Quantitative lower growth on a single state for a fixed smooth translation -/
noncomputable section
namespace ADM.Quantum.NormalField.Resolution
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
open Shear Weak
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 180000
variable {D E : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {j : D →ₗ[ℂ] E} {B P Q T : Op D} {x z w : D} {a b : ℝ}

def depth (k : ℕ) := k+1 + (2*(k+1)+1)
def start (k : ℕ) := (rate k ^ (k+1))⁻¹

theorem end_rate (k : ℕ) :
    coef fixed (frequencies.seq k) * (rate k ^ depth k * start k) = rate k := by
  rw [depth,pow_add,start,mul_comm _ (rate k ^ (2*(k+1)+1)),mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ (rate_pos k).ne'),mul_one]
  exact fixed_coef k

/-- Only 3k+5 inverses on a single vector at frequency (k+2)². -/
def Tests (A : ℕ → Op D) (x : D) (k : ℕ) : Prop :=
  Grid (A (frequencies.seq k)) x (start k) (rate k) (depth k)

theorem trade (k : ℕ) (q : Sym j Q) (s : Sym j B) (p : Sym j P)
    (heat : move B Q = ((rate k^2:ℝ):ℂ) • Q)
    (translation : move P Q = (coef fixed (frequencies.seq k):ℂ) • (1:Op D))
    (hx : ‖j x‖ = 1) (g : Grid Q x (start k) (rate k) (depth k)) :
    rate k ≤ ‖j (Q x)‖ / rate k ^ k +
      3*((k:ℝ)+2) * ‖j (B x)‖ + 2 * ‖j (P x)‖ := by
  have r := rate_pos k
  have e := finite_cost q s p (rate_ge k)
    (show 0 ≤ start k by unfold start; positivity) _ heat translation (end_rate k) hx g
  have m := mul_le_mul_of_nonneg_right e r.le
  rw [one_mul,add_mul,add_mul,div_mul_cancel₀ _ r.ne',div_mul_cancel₀ _ r.ne'] at m
  have a : start k * ‖j (Q x)‖ * rate k = ‖j (Q x)‖ / rate k ^ k := by
    rw [start,pow_succ]
    field_simp
  have b : (depth k : ℝ) + 2 = 3*((k:ℝ)+2) := by
    unfold depth
    push_cast
    ring
  rwa [a,b] at m

theorem exceeds (k : ℕ) (q : Sym j Q) (s : Sym j B) (p : Sym j P)
    (heat : move B Q = ((rate k^2:ℝ):ℂ) • Q)
    (translation : move P Q = (coef fixed (frequencies.seq k):ℂ) • (1:Op D))
    (hx : ‖j x‖ = 1) (g : Grid Q x (start k) (rate k) (depth k))
    {C : ℝ} (hc : 0 ≤ C)
    (hk : C + 3*‖j (B x)‖ + 2*‖j (P x)‖ < (k:ℝ)) :
    C * rate k ^ k < ‖j (Q x)‖ := by
  rw [← lt_div_iff₀ (pow_pos (rate_pos k) k)]
  have v := trade k q s p heat translation hx g
  rw [rate_sq k] at v ⊢
  have b := mul_lt_mul_of_pos_right hk (show 0 < (k:ℝ)+2 by positivity)
  have c := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (add_nonneg hc (norm_nonneg (j (P x))))
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (norm_nonneg (j (P x))),norm_nonneg (j (P x))]
#print axioms end_rate
#print axioms trade
#print axioms exceeds
end ADM.Quantum.NormalField.Resolution

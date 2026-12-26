import Formal.ClockInterveneAuditAxes

/-! Saturate every supporting line with positive weights using a superposition of the uniform register and its restriction to one setting per diagonal. -/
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
namespace Example
def valAt (a : ℝ) (q : Question m) := a + leading 1 q
def norm (m : ℕ) (a : ℝ) := (m:ℝ)*m * (a^2 + (2*a+1)*ceiling m)
def source (m : ℕ) (a : ℝ) : Table (Question m × Unit) :=
  fun i j => ↑((norm m a)⁻¹ * (valAt a i.1 * valAt a j.1))

variable [NeZero m] {a b : ℝ}

theorem norm_pos (ha : 0 < a) : 0 < norm m a := by
  have p := ceiling_positive m
  have n := NeZero.pos m
  unfold norm
  positivity

theorem normalized (a : ℝ) :
    ∑ q : Question m, valAt a q * valAt a q = norm m a := by
  have k (q : Question m) : valAt a q * valAt a q =
      a^2 + (2*a+1) * leading 1 q := by
    unfold valAt leading
    split_ifs <;> ring
  simp only [k,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,size]
  simp only [norm,Question,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  ring

theorem valid_input (ha : 0 < a) : State (source m a) := by
  constructor
  · change (∑ x : Question m × Unit, ↑((norm m a)⁻¹ *
        (valAt a x.1 * valAt a x.1)) : ℂ) = 1
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_unique,← ofReal_sum,← mul_sum,normalized,
      inv_mul_cancel₀ (norm_pos ha).ne',ofReal_one]
  have p : Positive (fun i j : Question m × Unit => (valAt a i.1:ℂ) * (valAt a j.1:ℂ)) :=
    ⟨Unit,inferInstance,fun i _ => valAt a i.1,by simp⟩
  simpa only [source,ofReal_mul] using
    (scale_pos p (inv_nonneg.mpr (norm_pos (m := m) ha).le))

theorem raw (a : ℝ) :
    pass model (trial device 0 0 0 (source m a)) =
      (norm m a)⁻¹ * (a+1)^2 * ((m:ℝ)*m * ceiling m) := by
  rw [chance,← size,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  simp only [source,ofReal_re,valAt,leading]
  split_ifs <;> ring

theorem checked (a : ℝ) :
    rate (source m a) = (norm m a)⁻¹ * (m:ℝ)*m * (a+ceiling m)^2 := by
  have u : ∑ q : Question m, valAt a q = (m:ℝ)*m * (a+ceiling m) := by
    simp only [valAt,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,size]
    simp only [Question,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    ring
  have h : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  simp only [rate,total,Fintype.sum_unique,reduced,source,← ofReal_sum,← ofReal_inv,
    ← ofReal_natCast,← ofReal_mul,ofReal_re,← mul_sum,← sum_mul,u]
  simp only [Question,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  field_simp

theorem sharp (ha : 0 < a) (c : ceiling m = a*b) :
    State (source m a) ∧ Invariant (ignoreLabel (fun _ => 0)) (source m a) ∧
      (1+b) * pass model (trial device 0 0 0 (source m a)) + (1+a) * rate (source m a) =
        (1+a)*(1+b) := by
  refine ⟨valid_input ha,calm _,?_⟩
  rw [raw,checked]
  have h := (norm_pos (m := m) ha).ne'
  field_simp
  rw [norm,c]
  ring
end Example
end Filter
end Internal
end Decision

end ClockNetwork.Intervene.Visibility

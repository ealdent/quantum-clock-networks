import Formal.ClockArithmeticClock

/-!
Binary storage at dyadic precision. A power law of exponent k
fixes the qubit cost to within an additive constant independent of m.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

open Register Storage
variable {X : Type} [Fintype X] {H P : Operator X}

def fits (H P : Operator X) (m q : ℕ) :=
  ∃ d ∈ sizes H P (1/2^m), d ≤ 2^q

theorem qubits {k : ℕ} (g : order H P k) :
    ∃ b : ℕ, ∀ m : ℕ, 1 ≤ m →
      fits H P m (m*k+b) ∧ ∀ q, fits H P m q → m*k ≤ q+b := by
  obtain ⟨c,C,h,_,t⟩ := g
  obtain ⟨b,u⟩ := pow_unbounded_of_one_lt (max (1/c) C) (show 1 < (2:ℝ) by norm_num)
  have l := (le_max_left _ _).trans u.le
  have r := (le_max_right _ _).trans u.le
  refine ⟨b,?_⟩
  intro m p
  have a : 1/(2:ℝ)^m ≤ 1/2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    simpa using pow_le_pow_right₀ (show 1 ≤ (2:ℝ) by norm_num) p
  obtain ⟨w,x,y⟩ := t _ (by positivity) a
  rw [div_pow,one_pow,← pow_mul,← div_eq_mul_one_div,le_div_iff₀ (by positivity)] at x
  rw [div_pow,one_pow,← pow_mul,← div_eq_mul_one_div,div_le_iff₀ (by positivity)] at y
  constructor
  · refine ⟨_,w,?_⟩
    have j := y.trans (mul_le_mul_of_nonneg_right r (by positivity))
    rw [mul_comm,← pow_add] at j
    exact_mod_cast j
  rintro q ⟨d,v,z⟩
  have e : (least H P (1/2^m):ℝ) ≤ (2:ℝ)^q := by exact_mod_cast (Nat.sInf_le v).trans z
  apply (pow_le_pow_iff_right₀ (show 1 < (2:ℝ) by norm_num)).mp
  rw [pow_add]
  have j := mul_le_mul (x.trans e) l (by positivity) (by positivity)
  exact le_trans (le_of_eq (by field_simp)) j

end ClockNetwork.Arithmetic

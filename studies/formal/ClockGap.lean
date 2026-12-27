import Formal.ClockPoincare

/-!
Variational gap in the single-particle sector with fixed response
rules. The upper and lower bounds differ by a factor tending to one.
Both include the full basis of records, including every invalid word.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Circle
open Token

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

omit [NeZero n] [Fact (2 < n)] in
section
variable {V B : Type} [DecidableEq V] [Fintype V] [Fintype B] {G : SimpleGraph V}

def quotients (f : Policy G B) : Set ℝ :=
  {q | ∃ u, centered f u ∧ 0 < weight u ∧ Token.energy f u / weight u = q}

def gap (f : Policy G B) : ℝ := sInf (quotients f)

theorem bounded (f : Policy G B) : BddBelow (quotients f) := by
  refine ⟨0,?_⟩
  rintro a ⟨u,_,p,rfl⟩
  exact div_nonneg (Token.nonneg ..) p.le

def upper (n : ℕ) : ℝ := baseRate n / multiplicity n

def lower (n : ℕ) : ℝ := upper n / (1+n*baseRate n)

end

variable {B : Type} [Fintype B] (f : Policy (graph n) B)

theorem first_trial : upper n ∈ quotients f := by
  have p : (n:ℝ) > 0 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have m := multiplicity_pos n
  have c : centered f (lift f ZMod.stdAddChar) := by
    simp only [centered,lift_on,sum_site f ZMod.stdAddChar,first_sum,smul_zero]
  have w : weight (lift f ZMod.stdAddChar) = multiplicity n * (n:ℝ) := by
    rw [lift_weight,sum_site_real f (fun i => Complex.normSq (ZMod.stdAddChar i))]
    simp [harmonic_unit,ZMod.card]
  refine ⟨_,c,by rw [w]; exact mul_pos m p,?_⟩
  rw [lift_energy f (track n),cycle_energy,first_weight,w,upper]
  field_simp

omit [Fintype B] [NeZero n] in
theorem lower_eq : lower n = (resistance n)⁻¹ := by
  have k := base_pos (n := n)
  have m := multiplicity_pos n
  rw [lower,upper,resistance]
  field_simp
  ring

theorem two_sided : lower n ≤ gap f ∧ gap f ≤ upper n := by
  refine ⟨le_csInf ⟨_,first_trial f⟩ ?_,csInf_le (bounded _) (first_trial f)⟩
  rintro q ⟨u,h,p,rfl⟩
  have k : 0 < resistance n := zero_lt_one.trans_le resistance_ge
  rw [lower_eq,le_div_iff₀ p,inv_mul_le_iff₀ k]
  exact poincare _ _ h

theorem gap_pos : 0 < gap f := by
  have k : 0 < resistance n := zero_lt_one.trans_le resistance_ge
  exact (show 0 < lower n from by rw [lower_eq]; exact inv_pos.mpr k).trans_le (two_sided f).1

end ClockNetwork.Circle

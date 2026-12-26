import Formal.ClockTrial
import Formal.ClockOscillation
import Formal.ClockCount

/-!
Each fixed-particle sector contains the same number of valid records.
Compare the amplitude first with that at its blank word, then with the
mean of the blank words. The two energies used in these steps are disjoint.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Circle
open Token

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

variable {B : Type} [Fintype B] (f : Policy (graph n) B)

def multiplicity (n : ℕ) : ℝ := (n.choose 2 : ℝ) + 1

omit [NeZero n] [Fact (2 < n)] [Fintype B] in
theorem multiplicity_ge (n : ℕ) : 1 ≤ multiplicity n := le_add_of_nonneg_left (Nat.cast_nonneg _)

omit [NeZero n] [Fact (2 < n)] [Fintype B] in
theorem multiplicity_pos (n : ℕ) : 0 < multiplicity n := lt_of_lt_of_le zero_lt_one (multiplicity_ge n)

omit [NeZero n] [Fact (2 < n)] [Fintype B] in
theorem by_site {V X I M : Type} [Fintype V] [Fintype X] [Fintype I] [AddCommMonoid M]
    (e : (V × I) ≃ X) (loc : X → V) (k : ∀ i j, loc (e (i,j)) = i) (w : V → M) :
    ∑ a, w (loc a) = Fintype.card I • (∑ i, w i) := by
  rw [← Equiv.sum_comp e (fun a => w (loc a)),Fintype.sum_prod_type,Finset.smul_sum]
  simp only [k,sum_const,card_univ]

theorem sum_site {M : Type} [AddCommMonoid M] (w : ZMod n → M) :
    ∑ a : Good f, w a.val.1 = (n.choose 2 + 1) • (∑ i, w i) := by
  let e := (pictures n).trans (refit (track n) f).symm
  have k (i : ZMod n) (j : Option (Gap n)) : (e (i,j)).val.1 = i := location i j
  simpa only [Fintype.card_option,gap_count] using by_site e (fun a => a.val.1) k w

theorem sum_site_real (w : ZMod n → ℝ) :
    ∑ a : Good f, w a.val.1 = multiplicity n * ∑ i, w i := by
  rw [sum_site,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]; rfl

def resistance (n : ℕ) : ℝ := multiplicity n * ((n:ℝ)+(baseRate n)⁻¹)

omit [NeZero n] [Fintype B] in
theorem resistance_ge : 1 ≤ resistance n := by
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from le_of_lt (lt_trans (by decide) (Fact.out : 2 < n)))
  exact one_le_mul_of_one_le_of_one_le (multiplicity_ge _) (p.trans
    (le_add_of_nonneg_right (inv_nonneg.mpr base_pos.le)))

variable (u : State (graph n) B → ℂ)

theorem fluctuation (a : Good f) (c : ℂ) :
    Complex.normSq (u a.val - c) ≤ ((n:ℝ)+(baseRate n)⁻¹) *
      (within f u a.val.1 + baseRate n * Complex.normSq (top u a.val.1 - c)) := by
  have p : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h := deviation f u (track n) a.val a.property
  rw [ZMod.card] at h
  have z := split_sq (u a.val - top u a.val.1) (top u a.val.1 - c) _ _ p (inv_pos.mpr (base_pos (n := n)))
  rw [sub_add_sub_cancel,div_inv_eq_mul,mul_comm (Complex.normSq (top u a.val.1-c))] at z
  exact z.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right ((div_le_iff₀ p).mpr (by rwa [mul_comm])) _)
    (add_nonneg p.le (inv_pos.mpr base_pos).le))

theorem arms_bound :
    ∑ a : Good f, Complex.normSq (u a.val - avg (top u)) ≤
      resistance n * ((∑ i, within f u i) + motion u) := by
  have h := sum_le_sum (s := univ) (fun a _ => fluctuation f u a (avg (top u)))
  rw [← mul_sum,sum_site_real f (fun i => within f u i +
    baseRate n * Complex.normSq (top u i - avg (top u))),sum_add_distrib,← mul_sum,
    mul_left_comm,← mul_assoc] at h
  have a := blank_variance (top u)
  rw [le_inv_mul_iff₀ base_pos] at a
  rw [motion,cycle_energy]
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add_left a _) (zero_le_one.trans resistance_ge))

theorem poincare (h : centered f u) : weight u ≤ resistance n * Token.energy f u := by
  have c := center_bound f u h (avg (top u))
  have low := split_lower f u
  rw [add_assoc] at low
  have r : 0 ≤ resistance n := zero_le_one.trans resistance_ge
  refine c.trans (le_trans ?_ (mul_le_mul_of_nonneg_left low r))
  rw [mul_add]
  exact add_le_add (le_mul_of_one_le_left (errors_nn ..) resistance_ge) (arms_bound f u)

end ClockNetwork.Circle

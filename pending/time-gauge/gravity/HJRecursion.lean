import HJClosed

/-! # All lapse equations and uniqueness on the integral-weight branch -/
noncomputable section
namespace ADM.Gradient.System
open Finset
variable {P X W : Type} [One P] [AddCommGroup W] [Module ℝ W]
variable (S : System P X W) (c : ℝ) (hc : c ≠ 0)
set_option maxHeartbeats 700000

private theorem cancel_weight (n : ℕ) (hc : c ≠ 0) :
    (2 / (c * wt n)) * (-(c * wt n) / 2) = -1 := by
  have hw := wt_ne n
  field_simp

include hc in
/-- Choosing the correction at unit lapse solves the equation at
every lapse. This is where the cyclic commutator calculation is used. -/
theorem all_lapses (n : ℕ) (N : P) :
    S.A c N (S.phase c n) + S.source N (S.phase c) n = 0 := by
  induction n using Nat.strong_induction_on generalizing N with
  | h n ih =>
    rw [S.phase_eq c n, map_smul, S.closed c N 1 n ih, S.A_source c N n, smul_smul,
      cancel_weight c n hc, neg_one_smul, neg_add_cancel]

include hc in
theorem first (N : P) :
    S.u N + (2*c) • S.g N S.v (S.phase c 0) = 0 := by
  rw [add_comm]
  exact S.all_lapses c hc 0 N

include hc in
theorem higher (N : P) (n : ℕ) :
    (2*c) • S.g N S.v (S.phase c (n+1)) +
      ∑ i ∈ antidiagonal n, S.g N (S.phase c i.1) (S.phase c i.2) = 0 :=
  S.all_lapses c hc (n+1) N

theorem source_congr {p q : ℕ → W} (N : P) (n : ℕ)
    (h : ∀ i < n, p i = q i) : S.source N p n = S.source N q n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [source, source, quad, quad]
    refine Finset.sum_congr rfl fun i hi => ?_
    have e := mem_antidiagonal.mp hi
    rw [h i.1 (by omega), h i.2 (by omega)]

include hc in
theorem unique (p : ℕ → W)
    (hw : ∀ n, S.E (p n) = wt n • p n)
    (he : ∀ n, S.A c 1 (p n) + S.source 1 p n = 0) :
    p = S.phase c := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hd := he n
    rw [S.source_congr 1 n ih, S.A_unit, hw, smul_smul] at hd
    have eq : S.source 1 (S.phase c) n = (-((-c/2)*wt n)) • p n := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_right hd
    rw [S.phase_eq c n, eq, smul_smul,
      show 2 / (c * wt n) * -(-c / 2 * wt n) = 1 by
        have h := wt_ne n
        field_simp, one_smul]

#print axioms all_lapses
#print axioms first
#print axioms higher
#print axioms unique
end ADM.Gradient.System

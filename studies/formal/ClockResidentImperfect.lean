import Formal.ClockResidentDistance

/-! A stability estimate for every mask question, based on observable
word weights and local error probabilities. No exact zero is needed. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Label
open Finset
variable {n : ℕ} [NeZero n] {R : Type} [Fintype R]
variable (win : Task n) (F : State n R) (p : R → Legal n)

theorem pay_sum :
    success win F p = ∑ w, paid (fun r => win w.1 (p r)) (F w) := sum_comm

theorem cost (d : ℝ) :
    (∑ w : Word n, 2 * (↑(n - depth w.1.val) : ℝ) * d) = (2*n*2^n:ℝ) * n * d := by
  rw [← sum_mul]
  have e := mean_cost (n := n)
  rw [words] at e
  have v := congrArg Nat.cast (α := ℕ) (β := ℝ) e
  push_cast at v
  rw [v]

variable (h : 2 ≤ n) (U x : ℝ) (tol : Tolerance h F U x) (hx : 0 ≤ x)
include tol hx
theorem compare_full :
    success win F p ≤ (optimum win:ℝ) * U + (2*n*2^n:ℝ) * n * (4*x*U) := by
  let G : State n R := fun w => F (full,label w)
  have sameLabel (w) : G w = G (full,label w) := by simp only [G,all]
  have cap (w) : Law.mass (G w) ≤ U := tol.cap _
  have hu : 0 ≤ U := le_trans (Law.positive_mass _) (tol.cap (full,zeroes n))
  have part (w : Word n) :
      paid (fun r => win w.1 (p r)) (F w) ≤ paid (fun r => win w.1 (p r)) (G w) +
        2 * (↑(n - depth w.1.val):ℝ) * (4*x*U) := by
    let T := fun r => win w.1 (p r)
    exact to_full h (fun v => paid T (F v)) _ (by positivity)
      (nearby h F U x tol hx T) _ w.1 w.2 le_rfl
  have e := sum_le_sum (s := univ) fun w _ => part w
  rw [sum_add_distrib,cost,← pay_sum,← pay_sum] at e
  exact e.trans (add_le_add_right (weighted win G p sameLabel U cap) _)

theorem robust (totalMass : (∑ r, ∑ w, Complex.normSq (F w r)) = (2*n*2^n:ℝ)) :
    rate win F p ≤ U * ((optimum win:ℝ)/(2*n*2^n) + 4*n*x) := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have m : 0 < (2*n*2^n:ℝ) := by positivity
  rw [rate,totalMass,div_le_iff₀ m]
  refine (compare_full win F p h U x tol hx).trans_eq ?_
  rw [mul_assoc U _ (2*n*2^n:ℝ),add_mul,div_mul_cancel₀ _ m.ne']
  ring

omit tol hx in
theorem minority (f : State 6 R) (b : R → Legal 6) (valid : Tolerance (by decide) f 1.002 0.001)
    (unit : (∑ r, ∑ w, Complex.normSq (f w r)) = 768) :
    rate poorer f b < 1/2 := by
  have k := robust poorer f b (by decide) _ _ valid (by norm_num) (by norm_num; exact unit)
  rw [six_poorer] at k
  linarith

end ClockNetwork.Resident.Ring.Label

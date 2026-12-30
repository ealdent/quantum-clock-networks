import ModularTime.GowIntrinsic

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}
/-! Power counting for excitation budgets with arbitrary real weights. -/

def budget (p : ℝ) (f : ℕ → ℝ) : Prop :=
  Summable (fun n => (tick n) ^ (-p) * f n)

theorem budget.lower {p r : ℝ} {f : ℕ → ℝ}
    (h : budget p f) (le : r ≤ p) : budget r f := by
  unfold budget at *
  refine Summable.of_norm_bounded h.abs (fun n => ?_)
  have a := tick_pos n
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg a.le _),
    abs_of_nonneg (Real.rpow_nonneg a.le _)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge a (tick_unit n) (neg_le_neg le)) (abs_nonneg _)

theorem budget.nat {f : ℕ → ℝ} {a : ℕ} :
    budget a f ↔ Summable (fun n => f n/(tick n)^a) := by
  simp only [budget,Real.rpow_neg (tick_pos _).le,Real.rpow_natCast,div_eq_mul_inv,
    mul_comm (f _)]

theorem budget.cubic {f : ℕ → ℝ} : budget 3 f ↔ finiteCost f := by
  simpa only [Nat.cast_ofNat,finiteCost] using (budget.nat (a:=3) (f:=f))

theorem budget.power {f : ℕ → ℝ} {a : ℕ} {p C : ℝ}
    (u : p+1 < a) (b : ∀ n, |f n| ≤ C*(tick n)^a) : budget p f := by
  have r := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr
    (show p-(a:ℝ)< -1 by linarith))
  unfold budget
  refine Summable.of_norm_bounded (r.mul_left C) (fun n => ?_)
  have h := tick_pos n
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos h _)]
  refine (mul_le_mul_of_nonneg_left (b n) (Real.rpow_nonneg h.le _)).trans_eq ?_
  rw [mul_left_comm,← Real.rpow_natCast (tick n) a,← Real.rpow_add h,tick,Real.inv_rpow (by positivity),
    Nat.cast_add,Nat.cast_one,show p-(a:ℝ) = -(-p+a) by ring,
    Real.rpow_neg (by positivity)]

def launchCost (z : ℝ) (n : ℕ) := rate (tick n) z + 1/rate (tick n) z - 2

theorem launch_bound (p : 0 < t) (n : ℕ) :
    |launchCost t n| ≤ (1/(64*t^4))*(tick n)^4 := by
  let a := rate (tick n) t
  have a0 : 0 < a := rate_pos _ _
  have b : 1 ≤ a := rate_one _ _
  have e : (a-1)*(a+1)=(tick n)^2/(4*t^2) := by
    unfold a
    rw [mul_comm,← sq_sub_sq,rate_sq,q]
    field_simp
    ring
  have w : a-1 ≤ (tick n)^2/(8*t^2) := by
    have r := mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ a+1 by linarith) (sub_nonneg.mpr b)
    rw [e] at r
    field_simp at r ⊢
    linarith
  have k : launchCost t n=(a-1)^2/a := by
    change a+1/a-2=_
    field_simp
    ring
  rw [k,abs_of_nonneg (by positivity)]
  refine (div_le_self (by positivity) b).trans ((pow_le_pow_left₀ (sub_nonneg.mpr b) w 2).trans_eq ?_)
  field_simp
  ring
end ModularTime.Gowdy


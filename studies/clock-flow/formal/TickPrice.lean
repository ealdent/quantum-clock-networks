import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Consequences of the variational and seam identities. -/
noncomputable section
namespace ClockFlow.Tick
variable {s a b c D V : ℝ}

theorem cheaper_mean {u v x y : ℝ} (price : a < b)
    (opt₁ : u + a*x ≤ v + a*y) (opt₂ : v + b*y ≤ u + b*x) :
    y ≤ x ∧ (y = x → v = u) := by
  constructor
  · by_contra! h
    nlinarith [mul_pos (sub_pos.mpr price) (sub_pos.mpr h)]
  · intro e; subst y; linarith

theorem initial_slope {A B : ℝ} (pos : 0 < c)
    (conserve : A+c^2-(B+1) = A-B) : c = 1 := by
  nlinarith

theorem read_price {f C : ℕ → ℝ} (p : 0 < s)
    (seam : ∀ j : ℕ, f j = s * (j:ℝ) * C j)
    (fold : HasSum (fun j => f j ^ 2) 1) :
    HasSum (fun j : ℕ => (j:ℝ)^2 * (C j)^2) (1/s^2) := by
  convert fold.mul_left (1/s^2) using 1
  · funext j
    rw [seam]
    field_simp
  · ring

theorem slope (p : 0 < s) (lo : 0 < b) (hi : b < D)
    (cost : V = s^2*(D-b/2)) :
    1 < s^2*D/V ∧ s^2*D/V < 2 := by
  have h : 0 < V := cost ▸ mul_pos (by positivity) (by linarith)
  constructor
  · apply (lt_div_iff₀ h).mpr
    nlinarith only [cost, mul_pos (sq_pos_of_pos p) lo]
  · apply (div_lt_iff₀ h).mpr
    nlinarith only [cost, mul_pos (sq_pos_of_pos p) (sub_pos.mpr hi)]

theorem price_derivative {P : ℝ → ℝ} (hs : 0 < s)
    (envelope : HasDerivAt P (1/2+D) (s^2))
    (value : P (s^2) = V+s^2*(1/2+D)) (cost : V = s^2*(D-b/2)) :
    HasDerivAt (fun r => (P (r^2)-r^2/2)/r) (b/2) s := by
  have h := (hasDerivAt_id' s).fun_pow 2
  convert ((envelope.comp (h := fun r : ℝ => r^2) s h).sub (h.div_const 2)).div (hasDerivAt_id' s) hs.ne' using 1
  simp only [Pi.sub_apply, Function.comp_apply, value, cost, Nat.cast_ofNat]
  field_simp
  ring

theorem dual_difference (s D J : ℝ) (p : 0 < D) :
    s*J - s^2*D = 1/D - D*(s-1/D)^2 + s*(J-2) := by
  field_simp
  ring

theorem airy_loss (a y : ℝ) :
    4*a^3/27 - (a*y^2-y^3) = (y-2*a/3)^2 * (y+a/3) := by ring

theorem leading_premium (a : ℝ) :
    (2*a/3)^6/720 = (4*a^3/27)^2/180 := by ring

end ClockFlow.Tick

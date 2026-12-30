import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Agreement with a commuting record after an adjacent swap. Stack the
prefix in the input, then put the suffix and projection onto the matching
record in F. Only the indicated contraction condition on F is used. -/
namespace ModularTime.Swap
open Real Finset
noncomputable section
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

abbrev Outcome := Bool × Bool
def bit (t : Bool) : ℝ := if t then 1 else -1

def test (A : V →ₗ[ℝ] V) (t : Bool) (x : V) : V :=
  (1/2:ℝ) • (x + bit t • A x)

def score (v : Outcome → W) : ℝ := ∑ k, ‖v k‖ ^ 2

omit [NormedSpace ℝ W] in
theorem reverse_triangle (u v : Outcome → W) :
    |√(score u) - √(score v)| ≤ √(score (u-v)) := by
  have pos (w : Outcome → W) : 0 ≤ score w := sum_nonneg fun _ _ => sq_nonneg _
  have h : (∑ k, (‖u k‖^2 - 2*(‖u k‖ * ‖v k‖) + ‖v k‖^2)) ≤ score (u-v) := by
    refine sum_le_sum fun k _ => ?_
    have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le (u k) (v k)) 2
    rw [sq_abs] at hh
    rw [Pi.sub_apply]
    linarith
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum] at h
  have q : (∑ k, ‖u k‖ * ‖v k‖) ≤ √(score u) * √(score v) :=
    Real.sum_mul_le_sqrt_mul_sqrt univ (fun k => ‖u k‖) (fun k => ‖v k‖)
  change score u - _ + score v ≤ _ at h
  apply (le_sqrt (abs_nonneg _) (pos _)).mpr
  rw [sq_abs]
  nlinarith only [h, q, sq_sqrt (pos u), sq_sqrt (pos v)]

def change (A B : V →ₗ[ℝ] V) (x : V) : V :=
  (1/4:ℝ) • (B (A x) - A (B x))

theorem swap_identity (A B : V →ₗ[ℝ] V) (x : V) (i j : Bool) :
    test B j (test A i x) - test A i (test B j x) =
      (bit i * bit j) • change A B x := by
  simp only [test, change, map_smul, map_add]
  module

theorem change_bound (A B : V →ₗ[ℝ] V) (x : V)
    (a : ∀ y, ‖A y‖ = ‖y‖) (b : ∀ y, ‖B y‖ = ‖y‖) :
    ‖change A B x‖ ≤ ‖x‖ / 2 := by
  have u := norm_sub_le (B (A x)) (A (B x))
  rw [b, a, a, b] at u
  rw [change, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
  linarith

theorem adjacent (A B : V →ₗ[ℝ] V) (F : Outcome → V →ₗ[ℝ] W) (x : V)
    (a : ∀ y, ‖A y‖ = ‖y‖) (b : ∀ y, ‖B y‖ = ‖y‖)
    (accept : ∀ y, ∑ k, ‖F k y‖ ^ 2 ≤ ‖y‖ ^ 2) :
    let u := fun k : Outcome => F k (test B k.2 (test A k.1 x))
    let v := fun k : Outcome => F k (test A k.1 (test B k.2 x))
    |√(score u) - √(score v)| ≤ ‖x‖ / 2 := by
  intro u v
  have eq (k : Outcome) : ‖(u-v) k‖ = ‖F k (change A B x)‖ := by
    simp only [u,v,Pi.sub_apply, ← map_sub, swap_identity, map_smul, norm_smul, norm_mul]
    have one (r : Bool) : ‖bit r‖ = 1 := by cases r <;> simp [bit]
    rw [one, one, one_mul, one_mul]
  apply (reverse_triangle u v).trans
  apply le_trans _ (change_bound A B x a b)
  unfold score
  simp_rw [eq]
  simpa only [sqrt_sq (norm_nonneg _)] using sqrt_le_sqrt (accept (change A B x))

/-- A finite mixture of two outcomes of a correct-copy experiment
preserves the sharp error law after averaging any number of prefixes. -/
theorem copy {J : Type*} [Fintype J] (q p success : J → ℝ)
    (hq : ∀ j, 0 ≤ q j) (total : ∑ j, q j = 1)
    (branch : ∀ j, q j * ((1 - p j)^3 + (p j)^3) ≤ success j) :
    let ε := ∑ j, q j * p j
    1 - ∑ j, success j ≤ 3*ε*(1-ε) := by
  intro ε
  have t := sum_le_sum (s := univ) (fun j _ =>
    (show q j * (1-3*ε^2) + (6*ε-3)*(q j*p j) ≤ q j * ((1-p j)^3 + (p j)^3) by
      nlinarith only [mul_nonneg (hq j) (sq_nonneg (p j-ε))]).trans (branch j))
  rw [sum_add_distrib, ← sum_mul, total, ← mul_sum] at t
  change 1*(1-3*ε^2) + (6*ε-3)*ε ≤ _ at t
  linarith

end
end ModularTime.Swap

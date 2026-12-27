import Formal.ClockWallCoherence

/-!
Convex mixtures of preparations, arbitrary finite readouts and a
size-dependent number of colors. Only the mean excess energy matters.
Below the inverse fourth power scale the visible error goes to zero.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle Program Readout

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open Filter Topology

variable {B Y : Type} [Fintype B] [Fintype Y] (F : Board (graph n) B) (h : Program.Field (ZMod n))
variable (e : (n:ZMod q) ≠ 0)

include e in
theorem mixture {A : Type} [Fintype A] (w : A → ℝ) (nn : ∀ a, 0 ≤ w a) (one : ∑ a, w a = 1)
    (u : A → Wave n q B) (unit : ∀ a, mass (u a) = 1)
    (M : ZMod n → Probe (Visible n B) Y) (K : Paint n q → Probe (Visible n B) Y)
    (same : ∀ t c, K (texture t c) = M t) :
    (observe M (Program.ground F h) - ∑ a, w a * observedBy K (u a))^2 ≤
      amplification n * ∑ a, w a * joint F h (u a) := by
  let p := observe M (Program.ground F h)
  let x := p - ∑ a, w a * observedBy K (u a)
  have b (a : A) : w a * (2*x*p - 2*x*observedBy K (u a) - x^2) ≤
      amplification n * (w a * joint F h (u a)) := by
    rw [mul_left_comm (amplification n)]
    refine mul_le_mul_of_nonneg_left ?_ (nn a)
    have k : (p - observedBy K (u a))^2 ≤ amplification n * joint F h (u a) :=
      coherent F h e (u a) M K (unit a) same
    nlinarith [sq_nonneg (x - (p - observedBy K (u a)))]
  have z := sum_le_sum (s := univ) (fun a _ => b a)
  simp only [mul_sub,mul_left_comm (w _) (2*x) (observedBy K _),sum_sub_distrib,← sum_mul,
    ← mul_sum,one,one_mul] at z
  unfold x p at z
  linarith

omit [Fact (2 < n)] [NeZero q] [NeZero n] in
theorem amplification_limit :
    Tendsto (fun k : ℕ => amplification k / (k:ℝ)^4)
      atTop (𝓝 ((8 * Real.pi^2)⁻¹)) := by
  refine (lower_limit.inv₀ (by positivity)).congr' ?_
  filter_upwards [eventually_ge_atTop 6] with k hk
  letI : Fact (2 < k) := ⟨by omega⟩
  rw [amplification,max_eq_right (cycle_factor k hk),lower_eq,mul_inv_rev,inv_inv,div_eq_mul_inv]
  rfl

omit [Fact (2 < n)] [NeZero q] [NeZero n] in
theorem accuracy_limit {N : ℕ → ℕ} (growth : Tendsto N atTop atTop)
    {E err : ℕ → ℝ} (control : ∀ k, (err k)^2 ≤ amplification (N k) * E k)
    (small : Tendsto (fun k => (N k:ℝ)^4 * E k) atTop (𝓝 0)) :
    Tendsto err atTop (𝓝 0) := by
  have d := (amplification_limit.comp growth).mul small
  rw [mul_zero] at d
  have t : Tendsto (fun k => (err k)^2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds d (Eventually.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [growth.eventually (eventually_gt_atTop 0)] with k hk
    have h : (N k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    exact (control k).trans_eq (by
      simp only [Function.comp_apply]; field_simp)
  have s := t.sqrt
  simp only [Real.sqrt_sq_eq_abs,Real.sqrt_zero] at s
  have r := s.neg
  rw [neg_zero] at r
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le r s
    (fun _ => neg_abs_le _) (fun _ => le_abs_self _)

end ClockNetwork.Wall

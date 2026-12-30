import ModularTime.LateSeries

noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology


abbrev SeqR := ℕ → ℝ
def Ball (x : SeqR) (r : ℝ) := ∀ j, |x j| ≤ r * inv2 j

variable {x y : SeqR} {r s : ℝ}

theorem Ball.pos (h : Ball x r) : 0 ≤ r :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h 0)) (inv2_pos _)

theorem Ball.zero (h : 0 ≤ r) : Ball 0 r :=
  fun j => by simpa using mul_nonneg h (inv2_pos j).le

theorem Ball.add (h : Ball x r) (g : Ball y s) : Ball (x+y) (r+s) := fun j => by
  rw [Pi.add_apply,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h j) (g j))

theorem Ball.sub (h : Ball x r) (g : Ball y s) : Ball (x-y) (r+s) := fun j => by
  rw [Pi.sub_apply,add_mul]
  exact (abs_sub _ _).trans (add_le_add (h j) (g j))

theorem Ball.mono (h : Ball x r) (d : r ≤ s) : Ball x s :=
  fun j => (h j).trans (mul_le_mul_of_nonneg_right d (inv2_pos j).le)

theorem Ball.sum (h : Ball x r) : Summable x :=
  (count_inv2.summable.mul_left r).of_norm_bounded fun j => by
    rw [Real.norm_eq_abs]
    exact h j

theorem Ball.abs_sum (h : Ball x r) : ∑' j, |x j| ≤ r * (5/3) := by
  have e := h.sum.abs.tsum_le_tsum h (count_inv2.summable.mul_left r)
  rw [count_inv2.summable.tsum_mul_left] at e
  exact e.trans (mul_le_mul_of_nonneg_left inv2_cost h.pos)

/-- The weighted sup ball is complete. A contraction on it has a fixed
point even if nothing is known about the map outside the ball. -/
theorem fixed (hr : 0 ≤ r) (F : SeqR → SeqR)
    (step : ∀ x, Ball x r → Ball (F x) r)
    (contract : ∀ x y, Ball x r → Ball y r → ∀ d, Ball (x-y) d →
       Ball (F x-F y) ((1/2)*d)) :
    ∃ x, Ball x r ∧ F x = x := by
  let X : ℕ → SeqR := fun n => F^[n] 0
  have sh (n : ℕ) : X (n+1) = F (X n) := Function.iterate_succ_apply' _ _ _
  have inside (n : ℕ) : Ball (X n) r := by
    induction n with
    | zero => exact Ball.zero hr
    | succ n ih => rw [sh]; exact step _ ih
  let b : ℕ → ℝ := fun n => (1/2:ℝ)^n*(r+r)
  have bn (j : ℕ) : Tendsto (fun n => b n * inv2 j) atTop (𝓝 0) := by
    have l := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simpa [b] using (l.mul_const (r+r)).mul_const (inv2 j)
  have edges (n k m : ℕ) (s : n ≤ k) (t : n ≤ m) : Ball (X k-X m) (b n) := by
    induction n generalizing k m with
    | zero => simpa [b] using (inside k).sub (inside m)
    | succ n ih =>
      cases k with
      | zero => omega
      | succ k =>
        cases m with
        | zero => omega
        | succ m =>
          rw [sh,sh,show b (n+1) = 1/2*b n by unfold b; rw [pow_succ]; ring]
          exact contract _ _ (inside _) (inside _) _ (ih _ _ (by omega) (by omega))
  have cs (j : ℕ) : CauchySeq fun n => X n j :=
    cauchySeq_of_le_tendsto_0 _ (fun k m n s t => by
      rw [Real.dist_eq]; exact edges n k m s t j) (bn j)
  choose z hz using fun j => cauchySeq_tendsto_of_complete (cs j)
  have bz : Ball z r := fun j => le_of_tendsto' (hz j).abs fun n => inside n j
  have near (n : ℕ) : Ball (X n-z) (b n) := by
    intro j
    refine le_of_tendsto ((tendsto_const_nhds (x := X n j)).sub (hz j)).abs ?_
    exact (eventually_ge_atTop n).mono fun m h => edges n n m le_rfl h j
  refine ⟨z,bz,?_⟩
  funext j
  have small : Tendsto (fun n => |X (n+1) j-F z j|) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => abs_nonneg _)
      (g := fun n => b (n+1)*inv2 j) _ ((bn j).comp (tendsto_add_atTop_nat 1))
    intro n
    dsimp only
    rw [sh,show b (n+1) = 1/2*b n by unfold b; rw [pow_succ]; ring]
    exact contract _ _ (inside n) bz _ (near n) j
  have lim := (((hz j).comp (tendsto_add_atTop_nat 1)).sub_const (F z j)).abs
  exact (sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique lim small))).symm

end ModularTime.Alarm


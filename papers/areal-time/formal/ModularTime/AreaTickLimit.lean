import ModularTime.AreaTickObstruction

/-! One sequence of finite cutoffs suffices for all fixed delays. No rate of
decay or growth of the clock is assumed in this diagonal argument. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Ticks
open Real Finset
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Filter
open scoped Topology

theorem diagonal {q : ℕ} {d : ℕ → ℕ → ℝ} (hq : 0 < q)
    (hd : ∀ k, q ≤ k → Tendsto (fun w => d w k) atTop (𝓝 0)) :
    ∃ n : ℕ → ℕ, (∀ w, 0 < n w) ∧ Tendsto n atTop atTop ∧
      ∀ w, (∑ k ∈ Ico q (n w), d w k) ≤ 1/(n w:ℝ) := by
  classical
  let P (w l : ℕ) := (∑ k ∈ Ico q l, d w k) ≤ 1/(l:ℝ)
  have h1 (w : ℕ) : P w 1 := by
    simp [P,Ico_eq_empty_of_le (show 1 ≤ q from hq)]
  let n (w : ℕ) := Nat.findGreatest (P w) (w+1)
  refine ⟨n,fun w => Nat.le_findGreatest (by omega) (h1 w),?_,
    fun w => Nat.findGreatest_spec (show 1 ≤ w+1 by omega) (h1 w)⟩
  apply tendsto_atTop.mpr
  intro l
  have hs : Tendsto (fun w => ∑ k ∈ Ico q (l+1), d w k) atTop (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finset_sum (f:=fun k w => d w k)
      (a:=fun _ => 0) (Ico q (l+1)) (fun k hk => hd k (mem_Ico.mp hk).1)
  filter_upwards [eventually_ge_atTop l,
    hs.eventually_lt_const (show (0:ℝ) < 1/((l+1:ℕ):ℝ) by positivity)] with w hw hw'
  exact (Nat.le_succ l).trans (Nat.le_findGreatest (Nat.succ_le_succ hw) hw'.le)

theorem growing_success {q : ℕ} {d e : ℕ → ℕ → ℝ} (hq : 0 < q)
    (hd : ∀ k, q ≤ k → Tendsto (fun w => d w k) atTop (𝓝 0))
    (he : ∀ w l, 0 ≤ e w l)
    (hb : ∀ w l, e w l ≤ 2*(∑ k ∈ Ico q l, d w k)) :
    ∃ n : ℕ → ℕ, (∀ w, 0 < n w) ∧ Tendsto n atTop atTop ∧
      Tendsto (fun w => e w (n w)) atTop (𝓝 0) ∧
      Tendsto (fun w => 4*π*√(1/(2*(n w:ℝ)))) atTop (𝓝 0) := by
  obtain ⟨n,hn,ht,hs⟩ := diagonal hq hd
  have hi := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ht
  refine ⟨n,hn,ht,?_,?_⟩
  · have hu := (hi.const_div_atTop 1).const_mul 2
    rw [mul_zero] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun w => he w _) (fun w => (hb w _).trans (mul_le_mul_of_nonneg_left (hs w)
        (by norm_num)))
  have hu := ((hi.const_mul_atTop (show (0:ℝ) < 2 by norm_num)).const_div_atTop 1).sqrt
  simpa only [Real.sqrt_zero,mul_zero,Function.comp_def] using hu.const_mul (4*π)

end ModularTime.Gowdy.HistoryReader.Ticks

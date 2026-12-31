import ModularTime.AreaBoundary

/-! The full WKB history threshold derived from the Gowdy moment equations.
Includes the massless iteration n=0. No exact solution is a hypothesis. -/
noncomputable section
namespace ModularTime.Gowdy.WKB
open Real Set Filter
open scoped Topology
set_option maxHeartbeats 1000000

variable {s t p : ℝ} {j : ℕ → ℕ} {w : Waves} {n : ℕ}

theorem quiet_unique (hs : 0 < s) (ht : 0 < t) (hj : Tendsto j atTop atTop)
    (he : Tendsto (fun i => lossAt n w s (j i)/(tick (j i))^(2*order n)) atTop (𝓝 0))
    (hf : Tendsto (fun i => lossAt n w t (j i)/(tick (j i))^(2*order n)) atTop (𝓝 0)) :
    s = t := by
  have h₁ := quiet_profile hs hj he
  have h₂ := quiet_profile ht hj hf
  obtain ⟨C,_,hu⟩ := variation n hs ht
  let X (i : ℕ) := lossAt (n+1) w s (j i)
  let Y (i : ℕ) := lossAt (n+1) w t (j i)
  let T (i : ℕ) := (tick (j i))^(2*order n)
  have hlim : Tendsto (fun i => Y i/T i-X i/T i) atTop (𝓝 0) := by
    have hh : Tendsto (fun i => tick (j i)) atTop (𝓝 0) := small_tick.comp hj
    have hv := (hh.const_mul C).mul (h₁.add_const 1)
    rw [mul_zero,zero_mul] at hv
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hv
    filter_upwards [hj.eventually hu] with i hi
    have hp : 0 < T i := pow_pos (tick_pos _) _
    rw [Function.comp_apply,← sub_div,abs_div,abs_of_pos hp]
    refine (div_le_div_of_nonneg_right (hi w) hp.le).trans_eq ?_
    change C*tick (j i)*(X i+T i)/T i = C*tick (j i)*(X i/T i+1)
    field_simp
  have heq := sub_eq_zero.mp (tendsto_nhds_unique (h₂.sub h₁) hlim)
  have hh := (div_eq_div_iff (pow_pos ht _).ne' (pow_pos hs _).ne').mp heq
  have hc := sq_pos_of_ne_zero (coeff_nonzero n)
  have hd : 0 < 2*order n := Nat.mul_pos (by decide) (order_pos n)
  exact (pow_left_inj₀ hs.le ht.le hd.ne').mp (mul_left_cancel₀ hc.ne' hh)

theorem disjoint (n : ℕ) (w : Waves) (hs : 0 < s) (ht : 0 < t)
    (hne : s ≠ t) (hp : ((2*order n:ℕ):ℝ) ≤ p+1) :
    ¬(regularAt p n w s ∧ regularAt p n w t) := by
  rintro ⟨ha,hb⟩
  have hc : budget p (fun i => lossAt n w s i + lossAt n w t i) := by
    unfold regularAt budget at *
    simpa only [mul_add] using ha.add hb
  have a := nonnegative n w hs
  have b := nonnegative n w ht
  have hd : 0 < 2*order n := Nat.mul_pos (by decide) (order_pos n)
  obtain ⟨j,hj,hlim⟩ := quiet hd (fun i => add_nonneg (a i) (b i)) hc hp
  apply hne
  apply quiet_unique (w:=w) (n:=n) hs ht hj
  · exact squeeze_zero (fun _ => div_nonneg (a _) (pow_pos (tick_pos _) _).le)
      (fun _ => div_le_div_of_nonneg_right (le_add_of_nonneg_right (b _)) (pow_pos (tick_pos _) _).le) hlim
  · exact squeeze_zero (fun _ => div_nonneg (b _) (pow_pos (tick_pos _) _).le)
      (fun _ => div_le_div_of_nonneg_right (le_add_of_nonneg_left (a _)) (pow_pos (tick_pos _) _).le) hlim

/-- The sharp threshold on the whole class of physical moment histories. -/
theorem dynamics (n : ℕ) (w : Waves) (p : ℝ) (hs : 0 < s) (ht : 0 < t) (hne : s ≠ t) :
    (p < 4*n+3 → (regularAt p n w s ↔ regularAt p n w t)) ∧
    (4*n+3 ≤ p → ¬(regularAt p n w s ∧ regularAt p n w t)) := by
  have hnum : ((2*order n:ℕ):ℝ) = 4*n + 4 := by unfold order;push_cast;ring
  exact ⟨fun h => propagate n w hs ht (by linarith),
    fun h => disjoint n w hs ht hne (by linarith)⟩

end ModularTime.Gowdy.WKB

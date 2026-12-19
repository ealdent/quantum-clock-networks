import Formal.ClockRefinement

/-!
Each exact lag has vanishing probability as the clock gets finer.
The scaled weights have a triangular profile. A fixed bin can instead
be tested without selecting an exact lag.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Hands

open Circle Filter Topology

def terms (n d : ℕ) := (if d = 0 then 1 else 0) + (↑((n-d)/2) : ℝ)

theorem rounding (n d : ℕ) (h : d ≤ n) :
    |terms n d - ((n:ℝ)-d)/2| ≤ 1 := by
  have a : (n:ℝ)-d-1 ≤ 2*((↑((n-d)/2)):ℝ) := by
    rw [sub_le_iff_le_add,sub_le_iff_le_add]
    exact_mod_cast (show n ≤ 2*((n-d)/2)+1+d by omega)
  have b : 2*((↑((n-d)/2)):ℝ) ≤ (n:ℝ)-d := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show 2*((n-d)/2)+d ≤ n by omega)
  unfold terms; split <;> exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem profile {d : ℕ → ℕ} {u : ℝ}
    (h : Tendsto (fun n => (d n:ℝ) / n) atTop (𝓝 u))
    (p : ∀ᶠ n in atTop, d n ≤ n) :
    Tendsto (fun n : ℕ => (n:ℝ) * mass n (d n)) atTop (𝓝 (1-u)) := by
  have k : Tendsto (fun n : ℕ => (terms n (d n) - ((n:ℝ)-d n)/2)/n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_atTop_nhds_zero_nat (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [p] with n a
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (show 0 ≤ (n:ℝ) by positivity)]
    exact div_le_div_of_nonneg_right (rounding _ _ a) (Nat.cast_nonneg _)
  have t := (k.add (((tendsto_const_nhds (x:=(1:ℝ))).sub h).div_const 2)).div
    volume_limit (by norm_num)
  rw [zero_add,show (1-u)/2/(1/2) = 1-u by ring] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have a : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have b := multiplicity_pos n
  rw [Pi.div_apply]
  change _ = (n:ℝ) * (terms n (d n) / Circle.multiplicity n)
  field_simp
  ring

theorem scaled_fringe {d : ℕ → ℕ} {u : ℝ} (ω : ℝ)
    (h : Tendsto (fun n => (d n:ℝ) / n) atTop (𝓝 u))
    (p : ∀ᶠ n in atTop, d n ≤ n) :
    Tendsto (fun n : ℕ => (n:ℂ) * ((mass n (d n):ℂ) * (step ω n)^(d n))) atTop
      (𝓝 ((1-u:ℂ) * Complex.exp (u * (ω * Complex.I)))) := by
  simpa only [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sub,
    Complex.ofReal_one,mul_assoc] using (profile h p).ofReal.mul (finer ω h)

end ClockNetwork.Hands

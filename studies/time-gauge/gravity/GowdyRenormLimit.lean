import GowdyRenormMean

/-!
# Sharp instantaneous ultraviolet behavior

The subleading inverse-frequency coefficient is forced by summability.
It also fixes the limiting square of the two-creation coefficient by the
exact single-oscillator determinant, independently of the starting area.
-/
noncomputable section
namespace ADM.Gowdy.Renorm
open Filter
open UV (freq freq_pos freq_ge freq_tendsto)
open scoped Topology
set_option maxHeartbeats 850000

variable {s t : ℝ}

theorem unique_subtraction {f g : ℕ → ℝ} {c : ℝ}
    (hf : Summable (fun n => |f n - (g n + c / freq n)|)) (d : ℝ) :
    Summable (fun n => f n - (g n + d / freq n)) ↔ d = c := by
  have h : Summable (fun n => f n - (g n + c / freq n)) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using hf)
  refine ⟨fun e => ?_,fun he => he.symm ▸ h⟩
  by_contra hn
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  refine ((e.sub h).div_const (c-d)).congr fun n => ?_
  have hu := sub_ne_zero.mpr (Ne.symm hn)
  have hk : 0 < (n:ℝ) + 1 := by positivity
  simp only [freq,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem subtraction_iff (hs : 0 < s) (ht : 0 < t) (d : ℝ) :
    Summable (fun n => (raw (freq n) s t).mean - (freq n/2 + d/freq n)) ↔
      d = 1/(16*t^2) := by
  apply unique_subtraction
  refine (mean_summable hs ht).congr fun n => ?_
  unfold counter
  have hp := freq_pos n
  have he : 1/(16*freq n*t^2) = 1/(16*t^2)/freq n := by field_simp
  rw [he]

theorem mean_limit (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun n => freq n * ((raw (freq n) s t).mean - freq n/2))
      atTop (𝓝 (1/(16*t^2))) := by
  have e : Tendsto (fun n => freq n * ((raw (freq n) s t).mean - counter (freq n) t))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_)
      (tendsto_const_nhds (x := meanBound (min s t)) |>.div_atTop freq_tendsto)
    have hp := freq_pos n
    dsimp only [Function.comp_apply]
    rw [abs_mul,abs_of_pos hp]
    refine (mul_le_mul_of_nonneg_left
      (mean_uniform (freq_ge n) (lt_min hs ht) (min_le_left _ _) (min_le_right _ _)) hp.le).trans_eq ?_
    field_simp
  have d := e.add_const (1/(16*t^2))
  rw [zero_add] at d
  refine d.congr' (Eventually.of_forall fun n => ?_)
  have hp := freq_pos n
  unfold counter
  field_simp
  ring

theorem pair_limit (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun n => ‖(raw (freq n) s t).pair‖ ^ 2) atTop (𝓝 (1/(16*t^2))) := by
  have h := mean_limit hs ht
  have d : Tendsto (fun n => (raw (freq n) s t).mean - freq n/2) atTop (𝓝 0) := by
    refine (h.div_atTop freq_tendsto).congr' (Eventually.of_forall fun n => ?_)
    exact mul_div_cancel_left₀ _ (freq_pos n).ne'
  have g := h.add (d.pow 2)
  rw [zero_pow (by norm_num),add_zero] at g
  refine g.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [raw_pair_sq (freq_pos n) hs ht]
  ring

theorem pair_not_summable (hs : 0 < s) (ht : 0 < t) :
    ¬ Summable (fun n => ‖(raw (freq n) s t).pair‖ ^ 2) := by
  intro h
  exact (by positivity : 0 < 1/(16*t^2)).ne'
    (tendsto_nhds_unique (pair_limit hs ht) h.tendsto_atTop_zero)

#print axioms unique_subtraction
#print axioms subtraction_iff
#print axioms mean_limit
#print axioms pair_limit
#print axioms pair_not_summable
end ADM.Gowdy.Renorm

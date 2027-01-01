import ModularTime.AreaEarlyLateBudget

/-! Both endpoints of the reduced Hamiltonian for any one history
of finite excitation at any one positive area. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set Filter Topology Cov WKB
set_option maxHeartbeats 1250000

def doublet (w : Waves) (t : ℝ) (n : ℕ) :=
  ((n:ℝ)+1)*rate (tick n) t/2*(w n).excess t
def hamiltonian (w : Waves) (t : ℝ) := ∑' n, doublet w t n

variable {t s : ℝ} {w : Waves}

theorem weight_one (n : ℕ) : (tick n)^(-(1:ℝ)) = (n:ℝ)+1 := by
  rw [Real.rpow_neg (tick_pos n).le,Real.rpow_one,tick,inv_inv]

theorem scaled_cell (w : Waves) (t : ℝ) (n : ℕ) :
    energyCell t (waveState w t) n = t^2*doublet w t n := by
  have he := excitation_at w t n
  rw [instantState] at he
  rw [energyCell,he,scaleCost,frequency,rate_rescale,productAt,doublet,excitation]
  ring

theorem finite_at (ht : 0 < t) :
    Summable (doublet w t) ↔ budget 1 (conserved w) := by
  constructor
  · intro hs
    apply ((wave_domains w ht).1 (by norm_num : (1:ℝ) < 5)).mpr
    unfold budget
    apply Summable.of_nonneg_of_le (fun n => mul_nonneg
      (rpow_pos_of_pos (tick_pos n) _).le ((w n).nonnegative ht)) _ (hs.mul_left 2)
    intro n
    rw [weight_one,doublet]
    have h := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ n+1) (rate_one (tick n) t))
      ((w n).nonnegative ht)
    linarith only [h]
  intro hw
  have he : Summable (fee t (waveState w t)) := by
    rw [fee_at w ht]
    unfold budget at hw
    simp_rw [weight_one] at hw
    exact hw
  have hg := (energy_precise ht (V:=waveState w t) (fun n => physical (w n) ht)
    he le_rfl).1
  apply (hg.mul_left (t^2)⁻¹).congr
  intro n
  rw [scaled_cell,inv_mul_cancel_left₀ (by positivity)]

theorem early_hamiltonian (hw : budget 1 (conserved w)) :
    Tendsto (fun t => t^2*hamiltonian w t) (𝓝[>] 0) (𝓝 continuum) := by
  have ha : ∀ᶠ t in 𝓝[>] 0, admissible (budgetSum 1 (conserved w)) t (waveState w t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine ⟨fun n => physical (w n) ht,?_⟩
    rw [fee_at w ht]
    unfold budgetSum
    unfold budget at hw
    simp_rw [weight_one] at hw ⊢
    exact ⟨hw,le_rfl⟩
  have h := uniform_limit (waveState w) (fun _ => budgetSum 1 (conserved w))
    (ha.mono fun _ h => h.1) (ha.mono fun _ h => h.2.1) (ha.mono fun _ h => h.2.2)
    (by simpa only [zero_mul] using allowance_low.mul_const (budgetSum 1 (conserved w)))
  simpa only [scaledEnergy,scaled_cell,tsum_mul_left,hamiltonian] using h

theorem late_hamiltonian (hw : budget 1 (conserved w)) :
    Tendsto (hamiltonian w) atTop (𝓝 (budgetSum 1 (conserved w)/2)) := by
  have hd : ∀ᶠ t in atTop, ∀ n : ℕ, |rate (tick n) t| ≤ 2 := by
    filter_upwards [eventually_gt_atTop (0:ℝ),(rate_high 1).eventually
      (ge_mem_nhds (by norm_num : (1:ℝ) < 2))] with t ht hu
    intro n
    rw [abs_of_pos (rate_pos _ _),← rate_rescale]
    exact (rate_anti ht (le_mul_of_one_le_left ht.le (by simp))).trans hu
  have h := (late_total (by norm_num : (1:ℝ)<5) hw (fun t n => rate (tick n) t)
    (fun n => rate_high (tick n)) hd).div_const 2
  apply h.congr' (Eventually.of_forall fun t => ?_)
  simp only [budgetSum,weight_one,excitation,hamiltonian,doublet,← tsum_div_const]
  apply tsum_congr
  intro n
  ring

theorem energy_law (hs : 0 < s) (hw : Summable (doublet w s)) :
    (∀ t, 0 < t → Summable (doublet w t)) ∧
    Tendsto (fun t => t^2*hamiltonian w t) (𝓝[>] 0) (𝓝 ((eulerMascheroniConstant+log 2)/8)) ∧
    Tendsto (hamiltonian w) atTop (𝓝 (budgetSum 1 (conserved w)/2)) := by
  have h := (finite_at hs).mp hw
  exact ⟨fun _ ht => (finite_at ht).mpr h,early_hamiltonian h,late_hamiltonian h⟩

end ModularTime.Gowdy.Early

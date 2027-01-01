import DeSitterFlowSelect
import DeSitterFlowTransfer

/-! # Failure in the original metric amplitude

The proof permits any fixed positive choice of momentum normalization
x + i 2p/(ρk). It uses only an axis and its doubled modes, and also
covers reciprocal endpoint scale factors. -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter
open ADM.Gowdy.UV (Step)
open Real Filter
open scoped Topology
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 220000

def changeUnits (ρ : ℝ) (M : Step) : Step := ⟨M.a,ρ*M.b,M.c/ρ,M.d⟩
def fixedRaw (ρ c k s t : ℝ) := changeUnits ρ (raw c k s t)

theorem fixedRaw_det {ρ : ℝ} (hp : 0 < ρ) (c k s t : ℝ) :
    (fixedRaw ρ c k s t).det = 1 := by
  have e (M : Step) : (changeUnits ρ M).det = M.det := by
    simp only [changeUnits,Step.det]
    field_simp
  rw [fixedRaw,e,raw_det]

theorem fixedRaw_action {ρ c k : ℝ} (hp : 0 < ρ) (hk : 0 < k)
    (f : Mode c k) (s t : ℝ) :
    (fixedRaw ρ c k s t).top (f.x s) (2*f.p s/(ρ*k)) = f.x t ∧
    (fixedRaw ρ c k s t).bot (f.x s) (2*f.p s/(ρ*k)) = 2*f.p t/(ρ*k) := by
  obtain ⟨e,g⟩ := raw_action hk f s t
  rw [← e,show 2*f.p t/(ρ*k) = (2*f.p t/k)/ρ by ring,← g]
  simp only [fixedRaw,changeUnits,Step.top,Step.bot]
  constructor <;> field_simp

theorem fixedRaw_re (ρ c s t : ℝ) {k : ℝ} (hk : 0 < k) :
    2*(fixedRaw ρ c k s t).beta.re =
      (size c s / size c t - size c t / size c s) * cos (k*(eta c t-eta c s)) +
        hubble c*(size c s+size c t)*(sin (k*(eta c t-eta c s)) / k) := by
  have hs := size_pos c s
  have ht := size_pos c t
  rw [fixedRaw,raw,original,original,transfer_rot,← mul_sub]
  simp only [Step.beta,changeUnits,comp,physical,rot,Step.adj,u]
  field_simp
  ring

theorem Square.axis_re {M : ℝ → Step} (h : Square M) :
    Tendsto (fun n => (M (freq (axis n))).beta.re) atTop (𝓝 0) := by
  unfold Square at h
  have e : Tendsto (fun n => ‖(M (freq (axis n))).beta‖) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,sqrt_sq (norm_nonneg _),Real.sqrt_zero] using
      (h.comp_injective axis_injective).tendsto_atTop_zero.sqrt
  exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _) e

private theorem sin_tail (θ : ℝ) :
    Tendsto (fun n => sin (freq (axis n)*θ) / freq (axis n)) atTop (𝓝 0) := by
  have e : Tendsto (fun n => freq (axis n)) atTop atTop := by
    simp only [axis_freq]
    exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm (fun n => ?_) (tendsto_inv_atTop_zero.comp e)
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (freq_pos _)]
  exact (div_le_div_of_nonneg_right (abs_sin_le_one _) (freq_pos _).le).trans_eq (one_div _)

private theorem cos_persistent (θ : ℝ) :
    ¬ Tendsto (fun n => cos (freq (axis n)*θ)) atTop (𝓝 0) := by
  intro h
  have d : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (by intro n; dsimp; omega) tendsto_id
  have h2 := h.comp d
  have e (n : ℕ) : freq (axis (2*n+1))*θ = 2*(freq (axis n)*θ) := by
    rw [axis_freq,axis_freq]
    push_cast
    ring
  simp only [Function.comp_def,e,cos_two_mul] at h2
  have h₀ := tendsto_nhds_unique h2 (((h.pow 2).const_mul 2).sub_const 1)
  norm_num at h₀

theorem fixedRaw_square_iff {c : ℝ} (hc : c ≠ 0) (ρ s t : ℝ) :
    Square (fun k => fixedRaw ρ c k s t) ↔ s = t := by
  constructor
  · intro h
    by_contra hd
    have hs := size_pos c s
    have ht := size_pos c t
    have a : size c s / size c t - size c t / size c s ≠ 0 := by
      intro e
      have k := (div_eq_div_iff ht.ne' hs.ne').mp (sub_eq_zero.mp e)
      exact rates_separate hc hd ((sq_eq_sq₀ hs.le ht.le).mp (by simpa [sq] using k))
    have e := (h.axis_re.const_mul 2).sub ((sin_tail (eta c t-eta c s)).const_mul
      (hubble c*(size c s+size c t)))
    simp only [fixedRaw_re ρ c s t (freq_pos _),add_sub_cancel_right,mul_zero,sub_zero] at e
    apply cos_persistent (eta c t-eta c s)
    simpa only [inv_mul_cancel_left₀ a,mul_zero] using e.const_mul
      (size c s / size c t - size c t / size c s)⁻¹
  · rintro rfl
    have e : changeUnits ρ ident = ident := by simp [ident,changeUnits]
    simp only [fixedRaw,raw_self,e]
    exact square_ident

theorem raw_square_iff {c : ℝ} (hc : c ≠ 0) (s t : ℝ) :
    Square (fun k => raw c k s t) ↔ s = t := by
  have e (M : Step) : changeUnits 1 M = M := by simp [changeUnits]
  simpa only [fixedRaw,e] using fixedRaw_square_iff hc 1 s t

#print axioms fixedRaw_action
#print axioms fixedRaw_det
#print axioms fixedRaw_re
#print axioms fixedRaw_square_iff
#print axioms raw_square_iff

end ADM.Quantum.HJ.Flow.DeSitter

import TorusFluctReadError

/-! # Quantitative calibration of noisy entries, including positivity of both denominators -/
noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter Set
open scoped Topology Uniformity ComplexConjugate
set_option maxHeartbeats 500000
variable {a T h t s ε δ : ℝ} {R : Family}

theorem log_error {x y : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) (hy : δ ≤ y) :
    δ * |Real.log x - Real.log y| ≤ |x-y| := by
  have step {u v : ℝ} (hu : δ ≤ u) (hv : δ ≤ v) :
      Real.log u - Real.log v ≤ |u-v| / δ := by
    have gu := hδ.trans_le hu
    have gv := hδ.trans_le hv
    rw [← Real.log_div gu.ne' gv.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos gu gv)).trans ?_
    rw [div_sub_one gv.ne']
    exact div_le_div₀ (abs_nonneg _) (le_abs_self _) hδ hv
  rw [← le_div_iff₀' hδ,abs_le]
  have h := step hy hx
  rw [abs_sub_comm] at h
  exact ⟨by linarith only [h],step hx hy⟩

def noiseRange (a T : ℝ) := min (min 1 (floorP a T)) (minRate a T / (3 * noiseGain a T))

theorem noiseRange_pos (ha : a ≠ 0) (T : ℝ) : 0 < noiseRange a T :=
  lt_min (lt_min zero_lt_one (floorP_pos a T))
    (div_pos (minRate_pos ha T) (mul_pos (by norm_num) (noiseGain_pos a T)))

theorem decode_error {p : ℝ × ℝ} (ha : a ≠ 0) (ht : |t| ≤ T)
    (hp : dist p (entries (solution a) t) ≤ noiseRange a T) :
    floorP a T ≤ p.1 ∧ Real.exp (-(3*T))/2 ≤ 1 - 3 * recover p / a ∧
      minRate a T * |decode a p - t| ≤ noiseGain a T * dist p (entries (solution a) t) := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hp
  obtain ⟨hp₁,hp₂⟩ := recover_error a ht h₁
  let x := 1 - 3 * recover p / a
  let y := Real.exp (-(3*t))
  let d := Real.exp (-(3*T))/2
  have hd : 0 < d := half_pos (Real.exp_pos _)
  have hm : |a| * d = minRate a T := by unfold minRate d; ring
  have hA := abs_pos.mpr ha
  have hY : 2*d ≤ y := by
    dsimp [d,y]
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact Real.exp_le_exp.mpr (by linarith only [(abs_le.mp ht).2])
  have he : |a| * |x-y| ≤ 3 * (noiseGain a T * dist p (entries (solution a) t)) := by
    rw [← abs_mul,show a*(x-y) = -(3:ℝ) * (recover p - elapsed a t) by
      dsimp [x,y,elapsed]; field_simp; ring,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<3)]
    exact mul_le_mul_of_nonneg_left hp₂ (by norm_num)
  have hb : |x-y| ≤ d := by
    rw [← mul_le_mul_iff_right₀ hA,hm]
    refine he.trans ?_
    rw [← mul_assoc]
    exact (le_div_iff₀' (mul_pos (by norm_num) (noiseGain_pos a T))).mp h₂
  have hX : d ≤ x := by linarith only [hY,(abs_le.mp hb).1]
  refine ⟨hp₁,hX,?_⟩
  have hl := mul_le_mul_of_nonneg_left (log_error hd hX (show d ≤ y by linarith only [hd,hY])) hA.le
  rw [← mul_assoc,hm] at hl
  rw [show decode a p - t = -(Real.log x - Real.log y)/3 by
    dsimp [x,y,decode]; rw [Real.log_exp]; ring,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<3)]
  linarith only [hl,he]

#print axioms log_error
#print axioms noiseRange_pos
#print axioms decode_error

end ADM.Quantum.Osgood.Fluct

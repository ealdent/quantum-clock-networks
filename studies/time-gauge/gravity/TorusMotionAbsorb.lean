import TorusMotionAbsorbLimit

/-! # Excess controls the metric gradient and the weak momentum

All constants are uniform in the point and the atlas. In particular the
coefficient error allowed below is independent of Fourier approximation
accuracy and of the wave. -/
noncomputable section
namespace ADM.Quantum.Motion
open TorusSpace Wheeler
open TorusAtlas (Atlas Ball)
open TorusStaticKin (reduce lap reduce_trace)
open TorusLapse (Cap)
open Real (exp sqrt)
open LatticeLift (kin)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1300000

variable {s c A ε η K : ℝ} {u : Atlas s c} {d : TorusAtlas.State}

theorem waveEnergy_weak (h : AbsorbData u d A ε)
    (ha : 1 ≤ A) (he : 0 ≤ ε) (hs : A * ε ≤ 1/100000000) (F : Tensor R) :
    |avg (pair F (waveP u d))| ≤ 27540*A^2 * H1 F * sqrt (excess u d) := by
  have hh : |avg (pair F (waveP u d))| ≤
      27540*A^2 * H1 F * (sqrt (excess u d) + 0) := by
    apply absorb_zero_limit (F:=fun y => 27540*A^2 * H1 F * (sqrt (excess u d)+y))
      (by fun_prop)
    intro y hy
    obtain ⟨f,_,_,hb⟩ := waveEnergy_choose h ha he hs hy
    refine (gauge_weak (low_q_const h.ball) h.background _ F f).trans ?_
    have hn : 0 ≤ H1 F := add_nonneg (M_nonneg _) (G_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left hb hn]
  rwa [add_zero] at hh

/-- The trace mean has a further small factor even though no derivative
of the uncorrected wave momentum occurs in the right hand side. -/
theorem waveEnergy_mean (h : AbsorbData u d A ε)
    (ha : 1 ≤ A) (he : 0 ≤ ε) (hs : A * ε ≤ 1/100000000) :
    |avg (pair (g (u.core (low d))).q (waveP u d))| ≤
      1000000 * A^2 * ε * sqrt (excess u d) := by
  rw [trace_split h,map_add]
  refine (abs_add_le _ _).trans (add_le_add h.mean (waveEnergy_weak h ha he hs _) |>.trans ?_)
  have hn := Real.sqrt_nonneg (excess u d)
  have hp : 0 ≤ A := by linarith only [ha]
  have hl : A ≤ A^2 := by linarith only [mul_le_mul_of_nonneg_left ha hp]
  have hh := mul_le_mul_of_nonneg_left (cap_H1 h.coeff h.deriv)
    (mul_nonneg (sq_nonneg A) hn)
  linarith only [hh,mul_le_mul_of_nonneg_left (waveEnergy_gradient h ha he hs) he,
    mul_le_mul_of_nonneg_right hl (mul_nonneg he hn),
    mul_nonneg (sq_nonneg A) (mul_nonneg he hn)]

/-- Explicit form for assembling the small-data estimates. -/
theorem absorb_at (h : AbsorbData u d A ε)
    (ha : 1 ≤ A) (he : 0 ≤ ε) (hs : A * ε ≤ 1/100000000) :
    Absorbed u d (27540*A^2) := by
  refine ⟨(waveEnergy_pos h ha he hs).1,?_,waveEnergy_weak h ha he hs,?_⟩
  · refine (waveEnergy_gradient h ha he hs).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    have ha' : 0 ≤ A := by linarith only [ha]
    linarith only [ha,mul_le_mul_of_nonneg_left ha ha']
  · intro y hy
    obtain ⟨f,hf,hc,hb⟩ := waveEnergy_choose h ha he hs hy
    refine ⟨f,hf,hc,hb.trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ (add_nonneg (Real.sqrt_nonneg _) hy.le)
    linarith only [sq_nonneg A]

/-- The common smallness scale is chosen after the mean-free source bound A.
It works for every configuration meeting the listed estimates. -/
theorem absorb {A : ℝ} (ha : 1 ≤ A) :
    ∃ K > (0:ℝ), ∃ ε > (0:ℝ), ∀ {s c : ℝ} {u : Atlas s c} {d : TorusAtlas.State},
      AbsorbData u d A ε → Absorbed u d K := by
  have hp : 0 < A := by linarith only [ha]
  refine ⟨27540*A^2,by positivity,1/(100000000*A),by positivity,?_⟩
  intro s c u d h
  exact absorb_at h ha (by positivity) (by field_simp; norm_num)

#print axioms waveEnergy_weak
#print axioms waveEnergy_mean
#print axioms absorb_at
#print axioms absorb
end ADM.Quantum.Motion

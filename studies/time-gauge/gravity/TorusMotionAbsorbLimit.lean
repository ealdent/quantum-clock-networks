import TorusMotionAbsorbScalar

/-! # Removing the Fourier tolerance in energy and momentum estimates -/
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

open Filter Set
open scoped Topology

theorem absorb_zero_limit {x : ℝ} {F : ℝ → ℝ}
    (hc : Continuous F) (h : ∀ η : ℝ, 0 < η → x ≤ F η) : x ≤ F 0 := by
  refine ge_of_tendsto (hc.continuousWithinAt (x := 0) (s := Ioi (0:ℝ))) ?_
  filter_upwards [self_mem_nhdsWithin] with η hη using h η hη

theorem waveEnergy_pos (h : AbsorbData u d A ε)
    (ha : 1 ≤ A) (he : 0 ≤ ε) (hs : A * ε ≤ 1/100000000) :
    0 ≤ excess u d ∧ G (waveQ d)^2 ≤ 16 * waveEnergy u d ∧
      waveEnergy u d ≤ 2 * A * excess u d := by
  have hx : G (waveQ d)^2 ≤ 16 * waveEnergy u d := by
    have hh : G (waveQ d)^2 ≤ 16 * waveEnergy u d + 48 * (0:ℝ)^2 := by
      apply absorb_zero_limit (F := fun y => 16 * waveEnergy u d + 48*y^2) (by fun_prop)
      intro y hy
      obtain ⟨f,hf,hc,ht⟩ := gauge_choose (low_q_const h.ball) (waveP u d) hy
      exact (le_add_of_nonneg_right (sq_nonneg _)).trans (absorb_estimate h ha he hs hy hf hc ht).1
    simpa using hh
  have hT : 0 ≤ waveEnergy u d := by linarith only [hx,sq_nonneg (G (waveQ d))]
  have hR : 0 ≤ excess u d := by
    rw [waveEnergy_eq h.ball]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (theta_pos h.ball).le) hT
  refine ⟨hR,hx,?_⟩
  have ht : exp (-d.1) * excess u d = theta u d * waveEnergy u d := by
    rw [waveEnergy_eq h.ball,← mul_assoc,← mul_assoc,← Real.exp_add,neg_add_cancel,
      Real.exp_zero,one_mul]
  linarith only [ht,mul_le_mul_of_nonneg_right h.time hR,
    mul_le_mul_of_nonneg_right (theta_range h.ball).1 hT]

private theorem small_sqrt {x r : ℝ} (ha : 1 ≤ A) (hr : 0 ≤ r)
    (hη : 0 ≤ η) (hx : x^2 ≤ 32*A*r + 48*η^2) :
    x ≤ 8*A * (sqrt r + η) := by
  have hA : 0 ≤ A := by linarith only [ha]
  have ha₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) ha 2
  have har : A*r ≤ A^2*r := by
    linarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg hA hr)]
  have hη₂ : η^2 ≤ A^2*η^2 := by
    linarith only [mul_le_mul_of_nonneg_right ha₂ (sq_nonneg η)]
  apply le_of_sq_le_sq _ (by positivity)
  have hsq : r + η^2 ≤ (sqrt r + η)^2 := by
    linarith only [Real.sq_sqrt hr,mul_nonneg (Real.sqrt_nonneg r) hη]
  linarith only [hx,mul_le_mul_of_nonneg_left hsq (sq_nonneg A),har,hη₂,
    mul_nonneg hA hr,sq_nonneg η]

theorem waveEnergy_gradient (h : AbsorbData u d A ε)
    (ha : 1 ≤ A) (he : 0 ≤ ε) (hs : A * ε ≤ 1/100000000) :
    G (waveQ d) ≤ 8*A * sqrt (excess u d) := by
  obtain ⟨hr,hx,ht⟩ := waveEnergy_pos h ha he hs
  simpa only [add_zero] using small_sqrt (x:=G (waveQ d)) ha hr
    (le_refl (0:ℝ)) (by linarith only [hx,ht])

theorem waveEnergy_choose (h : AbsorbData u d A ε)
    (ha : 1 ≤ A) (he : 0 ≤ ε) (hs : A * ε ≤ 1/100000000)
    (hη : 0 < η) :
    ∃ f : R, avg f = 0 ∧
      L (pair (g (u.core (low d))).q (reduce (g (u.core (low d))).b (waveP u d) f) -
        avg (pair (g (u.core (low d))).q (waveP u d)) • (1:R)) ≤ η ∧
      M (reduce (g (u.core (low d))).b (waveP u d) f) + W (grad chart f) ≤
        85 * A^2 * (sqrt (excess u d) + η) := by
  obtain ⟨f,hf,hc,ht⟩ := gauge_choose (low_q_const h.ball) (waveP u d) hη
  refine ⟨f,hf,hc,?_⟩
  obtain ⟨hr,_,hT⟩ := waveEnergy_pos h ha he hs
  obtain ⟨hmu,hsize⟩ := absorb_estimate h ha he hs hη hf hc ht
  let a := M (reduce (g (u.core (low d))).b (waveP u d) f)
  have ha' : 0 ≤ A := by linarith only [ha]
  have hy : a ≤ 8*A*(sqrt (excess u d)+η) := by
    apply small_sqrt ha hr hη.le
    change G (waveQ d)^2 + a^2 ≤ _ at hmu
    linarith only [hmu,hT,sq_nonneg (G (waveQ d))]
  have hz : G (waveQ d) + a + η ≤ 17*A*(sqrt (excess u d) + η) := by
    linarith only [waveEnergy_gradient h ha he hs,hy,
      mul_le_mul_of_nonneg_right ha hη.le,hη,mul_nonneg ha' (Real.sqrt_nonneg (excess u d))]
  refine hsize.trans ?_
  change 5*A*(G (waveQ d)+a+η) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hz ha']

#print axioms waveEnergy_pos
#print axioms waveEnergy_gradient
#print axioms waveEnergy_choose
end ADM.Quantum.Motion

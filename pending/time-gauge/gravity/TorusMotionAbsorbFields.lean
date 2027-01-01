import TorusMotionAbsorbTest

/-! # Bounds at an arbitrary trace corrector, before absorption -/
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

private theorem trace_centered {T : R} {m : ℝ} {f : R} (hf : avg f = 0)
    (he : L (T - m • (1:R)) ≤ η) : |avg (f * T)| ≤ W (grad chart f) * η := by
  have hx := (L_cs f (T - m • (1:R))).trans
    (mul_le_mul (gauge_poincare hf) he (L_nonneg _) (W_nonneg _))
  rwa [mul_sub,mul_smul_comm,mul_one,map_sub,map_smul,hf,smul_zero,sub_zero] at hx

/-- The elliptic estimate for the scalar correction uses the constraint
only weakly. In particular there is no estimate on the strong norm of B. -/
theorem trace_gradient (h : AbsorbData u d A ε) (ha : 1 ≤ A) (hη : 0 < η)
    {f : R} (hf : avg f = 0)
    (he : L (pair (g (u.core (low d))).q (reduce (g (u.core (low d))).b (waveP u d) f) -
      avg (pair (g (u.core (low d))).q (waveP u d)) • (1:R)) ≤ η) :
    W (grad chart f) ≤ 2 * (A * G (waveQ d) + 20412 * ε *
      (M (reduce (g (u.core (low d))).b (waveP u d) f) + W (grad chart f)) + η) := by
  have hε := (abs_nonneg _).trans (h.coeff 0 0 0)
  have hA : 0 ≤ A := by linarith only [ha]
  have hx := G_nonneg (waveQ d)
  have hm := M_nonneg (reduce (g (u.core (low d))).b (waveP u d) f)
  rcases (W_nonneg (grad chart f)).eq_or_lt with hw | hw
  · rw [← hw]
    positivity
  have hh := trace_centered hf he
  rw [reduce_trace,mul_sub,map_sub] at hh
  apply le_of_mul_le_mul_left _ hw
  linarith only [(abs_le.mp hh).2,(abs_le.mp (trace_test h hf)).1,
    gauge_gradient (low_q_const h.ball) h.background f]

/-- Explicit coercivity before absorbing the residual trace and the two
terms that still depend on the correcting potential. -/
theorem waveEnergy_raw (h : AbsorbData u d A ε) (f : R) :
    let x := G (waveQ d)
    let U := reduce (g (u.core (low d))).b (waveP u d) f
    let a := M U
    let b := W (grad chart f)
    let l := L (pair (g (u.core (low d))).q U)
    (x^2+a^2)/8 - l^2 - 326 * ε * x * (a+b) - ε * x^2 ≤ waveEnergy u d := by
  let q := (g (u.core (low d))).q
  let w := eval 0 (g (u.core (low d))).w
  let U := reduce (g (u.core (low d))).b (waveP u d) f
  let x := G (waveQ d)
  let a := M U
  let b := W (grad chart f)
  let l := L (pair q U)
  let k := avg (kin q (waveP u d) (waveP u d))
  have hε := (abs_nonneg _).trans (h.coeff 0 0 0)
  have hx : 0 ≤ x := G_nonneg _
  have ha : 0 ≤ a := M_nonneg _
  have hb : 0 ≤ b := W_nonneg _
  have hw : 1 / 2 ≤ w ∧ w ≤ 2 := absorb_weight h
  have hw0 : 0 ≤ w := by linarith only [hw.1]
  have hl : a^2/4 ≤ k + l^2/2 + ε*x*b :=
    (gauge_lower (low_q_const h.ball) h.background (waveP u d) f).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right h.div hb))
  have hkin : a^2/8 - l^2 - 2*ε*x*b ≤ w*k := by
    linarith only [mul_le_mul_of_nonneg_left hl hw0,
      mul_le_mul_of_nonneg_right hw.1 (sq_nonneg a),
      mul_le_mul_of_nonneg_right hw.2 (sq_nonneg l),
      mul_le_mul_of_nonneg_right hw.2 (show 0 ≤ ε*x*b by positivity)]
  have hc := (TorusStaticCurv.bounds_of_metric (waveQ_free d) h.full).1
  rw [← G_sq] at hc
  have ht : |avg (pair (waveTest u d) (waveP u d))| ≤ 324 * (ε*x) * (a+b) :=
    (gauge_weak (low_q_const h.ball) h.background (waveP u d) (waveTest u d) f).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h.test (by norm_num)) (add_nonneg ha hb))
  change (x^2+a^2)/8 - l^2 - 326 * ε * x * (a+b) - ε * x^2 ≤
    w*k - TorusStaticCurv.coeff (u.core d) (waveQ d) + _ + _
  change 1/8*x^2 ≤ _ at hc
  have hr := (abs_le.mp h.rest).1
  change -(ε * x^2) ≤ _ at hr
  linarith only [hkin,hc,(abs_le.mp ht).1,hr,show 0 ≤ ε*x*a by positivity]

#print axioms trace_gradient
#print axioms waveEnergy_raw
end ADM.Quantum.Motion

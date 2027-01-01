import TorusMotionAbsorb

/-! # Reverse bound and the two-sided comparison at one corrector -/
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

private theorem upper_scalar {x a b : ℝ}
    (ha : 1 ≤ A) (he : 0 ≤ ε) (hs : A*ε ≤ 1/100000000)
    (hx : 0 ≤ x) (hu : 0 ≤ a) (hη : 0 < η)
    (hg : a+b ≤ 5*A*(x+a+η)) :
    8*a^2 + 2*ε*x*b + 1/2*x^2 + 324*(ε*x)*(a+b) + ε*x^2 ≤
      9*(x^2+a^2+η^2) := by
  let y := x+a+η
  have hxy : x ≤ y := by unfold y; linarith only [hu,hη]
  have hy := hx.trans hxy
  have he' : ε ≤ 1/100000000 := by linarith only [hs,mul_le_mul_of_nonneg_right ha he]
  have hcost : ε*(a+b) ≤ 5/100000000*y := by
    change a+b ≤ 5*A*y at hg
    linarith only [mul_le_mul_of_nonneg_left hg he,mul_le_mul_of_nonneg_right hs hy]
  have hkin : 326*ε*x*(a+b) ≤ y^2/1000 := by
    linarith only [mul_le_mul_of_nonneg_right hcost hx,
      mul_le_mul_of_nonneg_left hxy hy,sq_nonneg y]
  have hy₂ : y^2 ≤ 3*(x^2+a^2+η^2) := by
    unfold y
    linarith only [sq_nonneg (x-a),sq_nonneg (x-η),sq_nonneg (a-η)]
  linarith only [hkin,hy₂,mul_le_mul_of_nonneg_right he' (sq_nonneg x),
    sq_nonneg x,sq_nonneg a,sq_nonneg η,show 0 ≤ ε*x*a by positivity]

theorem waveEnergy_upper (h : AbsorbData u d A ε)
    (hA : 1 ≤ A) (hs : A * ε ≤ 1/100000000)
    (hη : 0 < η) {f : R} (hf : avg f = 0)
    (hcenter : L (pair (g (u.core (low d))).q (reduce (g (u.core (low d))).b (waveP u d) f) -
      avg (pair (g (u.core (low d))).q (waveP u d)) • (1:R)) ≤ η) :
    waveEnergy u d ≤ 9*(G (waveQ d)^2 +
      M (reduce (g (u.core (low d))).b (waveP u d) f)^2 + η^2) := by
  let q := (g (u.core (low d))).q
  let w := eval 0 (g (u.core (low d))).w
  let U := reduce (g (u.core (low d))).b (waveP u d) f
  let x := G (waveQ d)
  let a := M U
  let b := W (grad chart f)
  let k := avg (kin q (waveP u d) (waveP u d))
  have hε := (abs_nonneg _).trans (h.coeff 0 0 0)
  have hx : 0 ≤ x := G_nonneg _
  have ha : 0 ≤ a := M_nonneg _
  have hb : 0 ≤ b := W_nonneg _
  have hw : 1 / 2 ≤ w ∧ w ≤ 2 := absorb_weight h
  have hw0 : 0 ≤ w := by linarith only [hw.1]
  have hl : k ≤ 4*a^2 + ε*x*b :=
    (gauge_upper (low_q_const h.ball) h.background (waveP u d) f).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right h.div hb))
  have hkin : w*k ≤ 8*a^2 + 2*ε*x*b := by
    linarith only [mul_le_mul_of_nonneg_left hl hw0,
      mul_le_mul_of_nonneg_right hw.2 (show 0 ≤ 4*a^2+ε*x*b by positivity)]
  have hc := (TorusStaticCurv.bounds_of_metric (waveQ_free d) h.full).2
  rw [← G_sq] at hc
  have ht : |avg (pair (waveTest u d) (waveP u d))| ≤ 324 * (ε*x) * (a+b) :=
    (gauge_weak (low_q_const h.ball) h.background (waveP u d) (waveTest u d) f).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h.test (by norm_num)) (add_nonneg ha hb))
  have hg := absorb_size hA hε hs hx ha hb hη (trace_gradient h hA hη hf hcenter)
  refine le_trans ?_ (upper_scalar hA hε hs hx ha hη hg)
  unfold waveEnergy
  rw [sub_eq_add_neg]
  exact add_le_add (add_le_add (add_le_add hkin hc) (abs_le.mp ht).2) (abs_le.mp h.rest).2

/-- Two-sided bounds for the actual Hamiltonian difference at a single
arbitrarily accurate choice of frozen scalar corrector. -/
theorem excess_sandwich (h : AbsorbData u d A ε)
    (ha : 1 ≤ A) (he : 0 ≤ ε) (hs : A * ε ≤ 1/100000000)
    (hη : 0 < η) :
    ∃ f : R, avg f = 0 ∧
      L (pair (g (u.core (low d))).q (reduce (g (u.core (low d))).b (waveP u d) f) -
        avg (pair (g (u.core (low d))).q (waveP u d)) • (1:R)) ≤ η ∧
      let S := G (waveQ d)^2 + M (reduce (g (u.core (low d))).b (waveP u d) f)^2
      S ≤ 32 * A * excess u d + 48 * η^2 ∧
      excess u d ≤ 18 * exp d.1 * (S + η^2) := by
  obtain ⟨f,hf,hc,ht⟩ := gauge_choose (low_q_const h.ball) (waveP u d) hη
  refine ⟨f,hf,hc,?_,?_⟩
  · linarith only [(absorb_estimate h ha he hs hη hf hc ht).1,(waveEnergy_pos h ha he hs).2.2]
  · have hw := waveEnergy_upper h ha hs hη hf hc
    rw [waveEnergy_eq h.ball]
    have ht' := (theta_range h.ball).2
    have hpos := Real.exp_pos d.1
    have ht₀ := theta_pos h.ball
    calc
      _ ≤ exp d.1 * theta u d * _ := mul_le_mul_of_nonneg_left hw (by positivity)
      _ ≤ exp d.1 * 2 * _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht' hpos.le) (by positivity)
      _ = _ := by ring

#print axioms waveEnergy_upper
#print axioms excess_sandwich
end ADM.Quantum.Motion

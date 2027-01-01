import TorusMotionAbsorbFields

/-! # Uniform constants in the scalar absorption inequalities -/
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

private theorem small_eps (ha : 1 ≤ A) (he : 0 ≤ ε)
    (hs : A * ε ≤ 1/100000000) : ε ≤ 1/100000000 := by
  linarith only [hs,mul_le_mul_of_nonneg_right ha he]

/-- The same upper bound controls both pieces of the gauge estimate.
The precision η remains free. -/
theorem absorb_size {x a b : ℝ}
    (ha : 1 ≤ A) (he : 0 ≤ ε) (hs : A * ε ≤ 1/100000000)
    (hx : 0 ≤ x) (hu : 0 ≤ a) (hw : 0 ≤ b) (hη : 0 < η)
    (hg : b ≤ 2 * (A*x + 20412*ε*(a+b) + η)) :
    a+b ≤ 5 * A * (x+a+η) := by
  have he' := small_eps ha he hs
  have h₁ : 40824 * ε ≤ 1/2 := by linarith only [he']
  have h₂ : b ≤ 4*(A*x+a+η) := by
    linarith only [hg,mul_le_mul_of_nonneg_right h₁ (add_nonneg hu hw),hu]
  linarith only [h₂,mul_le_mul_of_nonneg_right ha hx,mul_le_mul_of_nonneg_right ha hu,
    mul_le_mul_of_nonneg_right ha hη.le,hx,hη]

theorem absorb_scalar {x a b l T : ℝ}
    (ha : 1 ≤ A) (he : 0 ≤ ε) (hs : A * ε ≤ 1/100000000)
    (hx : 0 ≤ x) (hu : 0 ≤ a) (hl : 0 ≤ l) (hη : 0 < η)
    (hg : a+b ≤ 5 * A * (x+a+η))
    (ht : l ≤ ε*x + 11664*ε*(a+b) + η)
    (hk : (x^2+a^2)/8 - l^2 - 326*ε*x*(a+b) - ε*x^2 ≤ T) :
    x^2+a^2 ≤ 16*T + 48*η^2 := by
  let y := x+a+η
  have hxy : x ≤ y := by unfold y; linarith only [hu,hη]
  have hy := hx.trans hxy
  have he' := small_eps ha he hs
  have hcost : ε*(a+b) ≤ 5/100000000*y := by
    change a+b ≤ 5*A*y at hg
    linarith only [mul_le_mul_of_nonneg_left hg he,mul_le_mul_of_nonneg_right hs hy]
  have htrace : l ≤ y/1024 + η := by
    linarith only [ht,hcost,mul_le_mul_of_nonneg_right he' hx,hxy,hy]
  have htrace₂ : l^2 ≤ 2/1024^2*y^2 + 2*η^2 := by
    linarith only [pow_le_pow_left₀ hl htrace 2,sq_nonneg (y/1024-η)]
  have hkin : 326*ε*x*(a+b) ≤ y^2/1000 := by
    linarith only [mul_le_mul_of_nonneg_right hcost hx,
      mul_le_mul_of_nonneg_left hxy hy,sq_nonneg y]
  have hy₂ : y^2 ≤ 3*(x^2+a^2+η^2) := by
    unfold y
    linarith only [sq_nonneg (x-a),sq_nonneg (x-η),sq_nonneg (a-η)]
  linarith only [hk,htrace₂,hkin,hy₂,mul_le_mul_of_nonneg_right he' (sq_nonneg x),
    sq_nonneg x,sq_nonneg a,sq_nonneg η]

/-- Real-variable estimates at each approximately centered corrector. -/
theorem absorb_estimate (h : AbsorbData u d A ε)
    (ha : 1 ≤ A) (he : 0 ≤ ε) (hs : A * ε ≤ 1/100000000)
    (hη : 0 < η) {f : R} (hf : avg f = 0)
    (hc : L (pair (g (u.core (low d))).q (reduce (g (u.core (low d))).b (waveP u d) f) -
      avg (pair (g (u.core (low d))).q (waveP u d)) • (1:R)) ≤ η)
    (ht : L (pair (g (u.core (low d))).q (reduce (g (u.core (low d))).b (waveP u d) f)) ≤
      |avg (pair (g (u.core (low d))).q (waveP u d))| + η) :
    let U := reduce (g (u.core (low d))).b (waveP u d) f
    G (waveQ d)^2 + M U^2 ≤ 16 * waveEnergy u d + 48 * η^2 ∧
      M U + W (grad chart f) ≤ 5*A*(G (waveQ d)+M U+η) := by
  have hg := absorb_size ha he hs (G_nonneg _) (M_nonneg _) (W_nonneg _) hη
    (trace_gradient h ha hη hf hc)
  exact ⟨absorb_scalar ha he hs (G_nonneg _) (M_nonneg _) (L_nonneg _) hη hg
    (ht.trans (add_le_add (trace_mean h f) le_rfl)) (waveEnergy_raw h f),hg⟩

#print axioms absorb_scalar
#print axioms absorb_estimate
end ADM.Quantum.Motion

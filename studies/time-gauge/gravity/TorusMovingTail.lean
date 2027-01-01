import TorusMovingTailSeries

/-! # A single logarithmic loss for two inputs at the same scale -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open TorusSpace
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window domain)
open TensorForm (Index K_pos)
open LatticeAtlas (loss loss_pos)
open Osgood (lossLog lossLog_one lossLog_pos tailPrice tailPrice_nn tailTotal tailTotal_nn
  modalSlope_hasSum modalCurve_hasSum static_parameter perturb weighted_tail)
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

variable {s c a K D E : ℝ} {u : Atlas s c} {d z : Input}

/-- Both endpoints contribute to the analytic envelope. -/
private theorem position_envelope (hd : d ∈ domain s a) (hz : z ∈ domain s a) (i : Index) :
    |LatticeAtlas.coefficient (d.2.1.2 - z.2.1.2) i| ≤ exp (-(TensorForm.K i)) * (2*a) := by
  have bound (y : Input) (hy : y ∈ domain s a) :
      |LatticeAtlas.coefficient y.2.1.2 i| ≤ exp (-(TensorForm.K i)) * a := by
    have h := static_parameter hy 0 i
    rwa [show (perturb 0 y).2.1.2 = y.2.1.2 from sub_zero _] at h
  rw [show LatticeAtlas.coefficient (d.2.1.2 - z.2.1.2) i =
      LatticeAtlas.coefficient d.2.1.2 i - LatticeAtlas.coefficient z.2.1.2 i by
        simp only [LatticeAtlas.coefficient,BoundedContinuousFunction.sub_apply,mul_sub]]
  exact ((abs_sub _ _).trans (add_le_add (bound d hd) (bound z hz))).trans_eq (by ring)

private theorem curve_sq (hd : d ∈ domain s a) (hz : z ∈ domain s a)
    (hD : 1 ≤ D) (he : 0 < E) :
    J (displacement d z)^2 ≤
      lossLog D E ^ 2 * G (displacement d z)^2 + tailTotal (2*a) * E := by
  rw [J_sq,G_sq,TorusStaticCurv.energy_pair,displacement,tailTotal,
    mul_right_comm (tailPrice (2*a)) _ E]
  refine hasSum_le (fun i => ?_) (modalCurve_hasSum (d.2.1 - z.2.1))
    (((modalSlope_hasSum (d.2.1 - z.2.1)).mul_left (lossLog D E ^ 2)).add
      (LatticeAtlas.reciprocal_sum.hasSum.mul_left (tailPrice (2*a) * E)))
  let k := TensorForm.K i
  let q := LatticeAtlas.coefficient (d.2.1.2 - z.2.1.2) i
  change (k^2 * q)^2 ≤ lossLog D E ^ 2 * (k * q)^2 + tailPrice (2*a) * E * (1 / loss i)
  rcases le_total k (lossLog D E) with hl|hl
  · have ht := tailPrice_nn (2*a)
    have hi := loss_pos i
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [show (k^2 * q)^2 = k^2 * (k * q)^2 by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (K_pos i).le hl 2) (sq_nonneg _)
  · exact (weighted_tail hD he i q (position_envelope hd hz i) hl).trans
      (le_add_of_nonneg_left (by positivity))

private theorem curve_le (hd : d ∈ domain s a) (hz : z ∈ domain s a)
    (hD : 1 ≤ D) (he : 0 < E) (hg : G (displacement d z) ≤ K * sqrt E) :
    J (displacement d z) ≤ sqrt (K^2 + tailTotal (2*a)) * (sqrt E * lossLog D E) := by
  have ht := tailTotal_nn (2*a)
  have hl := lossLog_pos D E
  have hs := pow_le_pow_left₀ (G_nonneg _) hg 2
  rw [mul_pow,Real.sq_sqrt he.le] at hs
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (add_nonneg (sq_nonneg K) ht),mul_pow,Real.sq_sqrt he.le]
  refine (curve_sq hd hz hD he).trans ?_
  have hlow := mul_le_mul_of_nonneg_left hs (sq_nonneg (lossLog D E))
  have hhigh := le_mul_of_one_le_right (mul_nonneg ht he.le)
    (one_le_pow₀ (lossLog_one D E) (n := 2))
  exact (add_le_add hlow hhigh).trans_eq (by ring)

theorem strength_self (z : Input) : strength z z = 0 := by
  simp [strength,displacement,free,H2,H1,J,G,TorusStaticCurv.energy_pair,M,pair,dT]

/-- The same constant works for all pairs, cutoffs and majorants, including
zero. No positive lower bound for the energy is required. -/
theorem strength_le_log (w : Window u a) (hk : 1 ≤ K)
    (hC : ∀ d ∈ domain s a, ∀ z ∈ domain s a, d.1 = z.1 → Control u d z K)
    (hF : ∀ d ∈ domain s a, ∀ z ∈ domain s a, d.1 = z.1 →
      M (free d z) ≤ K * (sqrt (energy u d z) + H2 (displacement d z))) :
    ∃ C ≥ (0:ℝ), ∀ d ∈ domain s a, ∀ z ∈ domain s a, d.1 = z.1 →
      ∀ D E : ℝ, 1 ≤ D → 0 ≤ E → energy u d z ≤ E →
        strength d z ≤ C * (sqrt E * lossLog D E) := by
  have hk₀ := zero_le_one.trans hk
  let B := K + sqrt (K^2 + tailTotal (2*a))
  refine ⟨B + K * (1+B),by unfold B; positivity,?_⟩
  intro d hd z hz hr D E hD he hle
  have h := hC d hd z hz hr
  rcases he.eq_or_lt with h₀|h₀
  · have hzero := le_antisymm (hle.trans h₀.ge) h.pos
    have heq := h.eq_of_energy_eq_zero (w.inside d hd) (w.inside z hz) hr hzero
    rw [heq,strength_self,← h₀,Real.sqrt_zero,zero_mul,mul_zero]
  let R := sqrt E * lossLog D E
  have hs := Real.sqrt_le_sqrt hle
  have hR : sqrt (energy u d z) ≤ R :=
    hs.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) (lossLog_one D E))
  have hj := curve_le hd hz hD h₀ (h.gradient.trans (mul_le_mul_of_nonneg_left hs hk₀))
  have h₁ := h.first.trans (mul_le_mul_of_nonneg_left hR hk₀)
  have h₂ : H2 (displacement d z) ≤ B * R := by
    exact (add_le_add h₁ hj).trans_eq (add_mul _ _ _).symm
  have hp := (hF d hd z hz hr).trans (mul_le_mul_of_nonneg_left (add_le_add hR h₂) hk₀)
  refine (add_le_add h₂ hp).trans_eq ?_
  unfold R
  ring

#print axioms strength_self
#print axioms strength_le_log
end ADM.Quantum.Motion.Moving

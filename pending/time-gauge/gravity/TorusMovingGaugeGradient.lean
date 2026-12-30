import TorusMovingGaugeInvert

/-! # Scalar energy and trace with a nonzero divergence of the inverse metric -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open scoped Topology
open TorusSpace Wheeler
open LatticeLift (kin kin_add_left kin_add_right kin_scale_right)
open TorusStaticKin (lap hess correction reduce correction_pair kin_swap reduce_trace lap_add)
open TorusLapse (Cap)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000

variable {z : Q} {B A : Tensor R} {f w : R} {η ε : ℝ}

theorem div_bound (hd : ∀ x k, Cap x (dT chart k A) ε) :
    W (divT chart A) ≤ 9 * ε := by
  rw [show 9 * ε = 3*(3*ε) by ring]
  refine gauge_W_entries fun j => gauge_L_sum fun i => ?_
  have h := L_mul (f:=chart.d i (A i j)) (fun x => hd x i i j) 1
  rwa [mul_one,L_one,mul_one] at h

theorem lap_mean (hd : ∀ x k, Cap x (dT chart k A) ε) (f : R) :
    |avg (lap A f)| ≤ 9 * ε * W (grad chart f) := by
  rw [lap,gauge_hess_parts,abs_neg]
  exact (W_cs _ _).trans (mul_le_mul_of_nonneg_right (div_bound hd) (W_nonneg _))

theorem trace (hd : ∀ x k, Cap x (dT chart k (g z).b) ε)
    (hc : L (LatticeExact.center (pair (g z).q (reduce (g z).b B f))) ≤ η) :
    L (pair (g z).q (reduce (g z).b B f)) ≤
      |avg (pair (g z).q B)| + 9 * ε * W (grad chart f) + η := by
  let t := pair (g z).q B
  let e := t - lap (g z).b f
  have ht := L_add (LatticeExact.center e) (avg e • (1:R))
  rw [LatticeExact.center,sub_add_cancel,L_smul,L_one,mul_one] at ht
  have hm : |avg e| ≤ |avg t| + 9*ε*W (grad chart f) := by
    rw [show avg e = avg t - avg (lap (g z).b f) from map_sub avg _ _]
    exact (abs_sub _ _).trans (add_le_add le_rfl (lap_mean hd f))
  rw [reduce_trace] at hc ⊢
  change L (LatticeExact.center e) ≤ η at hc
  change L e ≤ |avg t| + _ + _
  rw [LatticeExact.center] at hc
  linarith only [hc,ht,hm]

/-- With no structural assumption on div A, the coefficient error consists
of a principal gradient term and a lower-order derivative of A. -/
theorem lap_test {δ : ℝ} (ha : ∀ x, Cap x A δ)
    (hd : ∀ x k, Cap x (dT chart k A) ε) (u f : R) :
    |avg (u * lap A f)| ≤
      9 * (δ * W (grad chart u) + ε * L u) * W (grad chart f) := by
  have hδ := (abs_nonneg _).trans (ha 0 0 0)
  have hc : W (divT chart (u • A)) ≤ 9 * (δ * W (grad chart u) + ε * L u) := by
    rw [show (9:ℝ) = 3*3 by norm_num,mul_assoc]
    refine gauge_W_entries fun j => gauge_L_sum fun i => ?_
    change L (chart.d i (u * A i j)) ≤ _
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm u,add_comm]
    exact (L_add _ _).trans (add_le_add
      ((L_mul (f:=A i j) (fun x => ha x i j) _).trans
        (mul_le_mul_of_nonneg_left (L_d _ _) hδ))
      (L_mul (f:=chart.d i (A i j)) (fun x => hd x i i j) u))
  rw [lap,← scale_pair,gauge_hess_parts,abs_neg]
  exact (W_cs _ _).trans (mul_le_mul_of_nonneg_right hc (W_nonneg _))

theorem gradient (hb : ∀ x, Cap x ((g z).q - delta) (1/256000))
    (hd : ∀ x k, Cap x (dT chart k (g z).b) ε) (he : ε ≤ 1/64000)
    (hf : avg f = 0) :
    W (grad chart f)^2 ≤ -2 * avg (f * lap (g z).b f) := by
  have hA : ∀ x k, Cap x (dT chart k ((g z).b - delta)) (1/64000) := by
    intro x k
    rw [dT_sub,dT_delta,sub_zero]
    exact (hd x k).le he
  have ht := lap_test (gauge_inverse hb) hA f f
  have hf₀ : avg (f * lap delta f) = -W (grad chart f)^2 := by
    rw [gauge_flat_lap,W_sq]
    simp only [TorusAtlas.Complementary.lap_apply,Finset.mul_sum,map_sum,
      LatticeGauge.parts,Finset.sum_neg_distrib,dot,grad]
  rw [show lap ((g z).b - delta) f = lap (g z).b f - lap delta f from sub_pair _ _ _,
    mul_sub,map_sub,hf₀] at ht
  linarith only [(abs_le.mp ht).2,mul_le_mul_of_nonneg_right (gauge_poincare hf)
    (W_nonneg (grad chart f)),sq_nonneg (W (grad chart f))]

theorem centered_test {a : R} (hf : avg f = 0)
    (ha : L (LatticeExact.center a) ≤ η) : |avg (f*a)| ≤ W (grad chart f) * η := by
  have h := (L_cs f (LatticeExact.center a)).trans
    (mul_le_mul (gauge_poincare hf) ha (L_nonneg _) (W_nonneg _))
  rwa [LatticeExact.center,mul_sub,mul_smul_comm,mul_one,map_sub,map_smul,hf,smul_zero,
    sub_zero] at h

/-- The scalar constraint need only be tested against f in this estimate. -/
theorem gradient_test (hb : ∀ x, Cap x ((g z).q - delta) (1/256000))
    (hd : ∀ x k, Cap x (dT chart k (g z).b) ε) (he : ε ≤ 1/64000)
    (hf : avg f = 0)
    (hc : L (LatticeExact.center (pair (g z).q (reduce (g z).b B f))) ≤ η) :
    W (grad chart f)^2 ≤
      2 * (W (grad chart f) * η - avg (f * pair (g z).q B)) := by
  have h := centered_test hf hc
  rw [reduce_trace,mul_sub,map_sub] at h
  linarith only [(abs_le.mp h).2,gradient hb hd he hf]

theorem gradient_bound (hb : ∀ x, Cap x ((g z).q - delta) (1/256000))
    (hd : ∀ x k, Cap x (dT chart k (g z).b) ε) (he : ε ≤ 1/64000)
    (hf : avg f = 0)
    (hc : L (LatticeExact.center (pair (g z).q (reduce (g z).b B f))) ≤ η)
    {r : ℝ} (hr : 0 ≤ r)
    (ht : |avg (f * pair (g z).q B)| ≤ W (grad chart f) * r) :
    W (grad chart f) ≤ 2 * (r + η) := by
  have hη := (L_nonneg _).trans hc
  rcases (W_nonneg (grad chart f)).eq_or_lt with hw | hw
  · rw [← hw]
    positivity
  apply le_of_mul_le_mul_left _ hw
  linarith only [gradient_test hb hd he hf hc,(abs_le.mp ht).1]

#print axioms div_bound
#print axioms lap_mean
#print axioms trace
#print axioms lap_test
#print axioms gradient
#print axioms centered_test
#print axioms gradient_test
#print axioms gradient_bound
end ADM.Quantum.Motion.Moving

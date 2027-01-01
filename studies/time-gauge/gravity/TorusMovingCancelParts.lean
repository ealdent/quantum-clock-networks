import TorusMovingCancelBase

/-! # A first-derivative estimate for the trilinear Hessian pairing on the torus -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open TorusSpace Wheeler
open TorusStaticKin (lap hess correction)
open TorusLapse (Cap)
open Finset
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {z z' : Q} {J J' : Tensor R} {a a' b : R} {ε δ m : ℝ}

/-- No symmetry of a coefficient array is required in this identity. -/
theorem triple_parts (a f : R) (i j k : I) :
    2 * avg (a * hess f i j * chart.d k f) =
      -avg (chart.d i a * chart.d j f * chart.d k f)
      - avg (chart.d j a * chart.d i f * chart.d k f)
      + avg (chart.d k a * chart.d i f * chart.d j f) := by
  calc
    _ = avg (a * chart.d i (chart.d j f * chart.d k f))
      + avg (a * chart.d j (chart.d i f * chart.d k f))
      - avg (a * chart.d k (chart.d i f * chart.d j f)) := by
        rw [two_mul,← map_add,← map_add,← map_sub]
        congr 1
        simp only [hess,jac,grad,Derivation.leibniz,smul_eq_mul]
        rw [chart.commute k i,chart.commute k j,chart.commute j i]
        ring
    _ = _ := by
      rw [LatticeGauge.parts,LatticeGauge.parts,LatticeGauge.parts]
      simp only [mul_assoc]
      ring

theorem triple_test (ha : ∀ x r, |eval x (chart.d r a)| ≤ ε)
    (f : R) (i j k : I) :
    |avg (a * hess f i j * chart.d k f)| ≤ 2 * ε * W (grad chart f)^2 := by
  have he : 0 ≤ ε := (abs_nonneg _).trans (ha 0 0)
  have hg := W_nonneg (grad chart f)
  have e (r p q : I) :
      |avg (chart.d r a * chart.d p f * chart.d q f)| ≤ ε * W (grad chart f)^2 := by
    rw [sq,← mul_assoc]
    refine (L_cs _ _).trans (mul_le_mul ?_ (L_d f q) (L_nonneg _) (by positivity))
    exact (L_mul (f:=chart.d r a) (fun x => ha x r) _).trans
      (mul_le_mul_of_nonneg_left (L_d f p) he)
  apply abs_le.mpr
  have v := triple_parts a f i j k
  have u := abs_le.mp (e i j k)
  have w := abs_le.mp (e j i k)
  have y := abs_le.mp (e k i j)
  have b : 0 ≤ ε * W (grad chart f)^2 := by positivity
  constructor <;> linarith only [v,u.1,u.2,w.1,w.2,y.1,y.2,b]

theorem hitHess_sub (C C' : I → I → I → I → R) (f : R) :
    hitHess C f - hitHess C' f =
      hitHess (fun i j k l => C i j k l - C' i j k l) f := by
  funext j
  simp only [hitHess,Pi.sub_apply,Pi.smul_apply,sub_mul,sum_sub_distrib,smul_sub]

theorem hitHess_norm {C : I → I → I → I → R}
    (hc : ∀ x i j k l, |eval x (C i j k l)| ≤ m) (f : R) :
    W (hitHess C f) ≤ (81/2:ℝ) * m * M (hess f) := by
  have hm := (abs_nonneg _).trans (hc 0 0 0 0 0)
  rw [hitHess,W_smul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    show 81/2 * m * M (hess f) = 1/2*(3*(3*(3*(3*(m*M (hess f)))))) by ring]
  refine mul_le_mul_of_nonneg_left (gauge_W_entries fun j => ?_) (by norm_num)
  refine gauge_L_sum fun i => gauge_L_sum fun k => gauge_L_sum fun l => ?_
  exact (L_mul (f:=C i j k l) (fun x => hc x i j k l) _).trans
    (mul_le_mul_of_nonneg_left (L_tensor (hess f) k l) hm)

private theorem sum3_bound {a : I → ℝ} {b : ℝ} (h : ∀ i, |a i| ≤ b) :
    |∑ i, a i| ≤ 3 * b := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa [I] using (sum_le_sum (s:=univ) fun i _ => h i)

/-- Only the derivative of the coefficient enters the bound. -/
theorem hitHess_test {C : I → I → I → I → R}
    (hc : ∀ x r i j k l, |eval x (chart.d r (C i j k l))| ≤ m) (f : R) :
    |avg (dot (hitHess C f) (grad chart f))| ≤ 81 * m * W (grad chart f)^2 := by
  have e : dot (hitHess C f) (grad chart f) =
      (1/2:ℝ) • (∑ j, ∑ i, ∑ k, ∑ l, C i j k l * hess f k l * chart.d j f) := by
    simp only [hitHess,dot,grad,Pi.smul_apply,smul_mul_assoc,sum_mul,smul_sum]
  rw [e,map_smul,smul_eq_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    show 81*m*W (grad chart f)^2 = 1/2*(3*(3*(3*(3*(2*m*W (grad chart f)^2))))) by ring]
  simp only [map_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine sum3_bound fun j => sum3_bound fun i => sum3_bound fun k => sum3_bound fun l => ?_
  exact triple_test (a:=C i j k l) (fun x r => hc x r i j k l) f k l j

#print axioms triple_parts
#print axioms triple_test
#print axioms hitHess_norm
#print axioms hitHess_test

end ADM.Quantum.Motion.Moving

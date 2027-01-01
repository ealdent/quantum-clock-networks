import TorusStaticRicFormula

/-! # Uniform estimate for the local curvature density variation

The coefficient at each of the 81 Hessian slots has magnitude at most
16 under the given inverse metric and volume bounds. Cauchy–Schwarz
applies before the periodic average is taken.
-/
noncomputable section
namespace ADM.Quantum.TorusStaticRic
open TorusSpace Finset
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1000000

private theorem contraction_bound (A H : I → I → Tensor ℝ)
    (hA : ∀ i j k l, |A i j k l| ≤ 16) :
    (∑ i, ∑ j, ∑ k, ∑ l, A i j k l * H i j k l)^2 ≤
      20736 * ∑ i, ∑ j, ∑ k, ∑ l, (H i j k l)^2 := by
  let a : I × I × I × I → ℝ := fun p => A p.1 p.2.1 p.2.2.1 p.2.2.2
  let d : I × I × I × I → ℝ := fun p => H p.1 p.2.1 p.2.2.1 p.2.2.2
  have ha : (∑ p, (a p)^2) ≤ 20736 := by
    calc
      _ ≤ ∑ _p : I × I × I × I, (16:ℝ)^2 := by
        refine sum_le_sum fun p _ => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hA _ _ _ _) 2
      _ = _ := by norm_num [I,Fintype.card_prod]
  have h := (sum_mul_sq_le_sq_mul_sq univ a d).trans
    (mul_le_mul_of_nonneg_right ha (sum_nonneg fun _ _ => sq_nonneg _))
  simpa only [a,d,Fintype.sum_prod_type] using h

private theorem coefficient_bound {b : Tensor ℝ} {v : ℝ}
    (hb : ∀ i j, |b i j| ≤ 2) (hv : |v| ≤ 2) (i j k l : I) :
    |v * (b i k * b j l - b i j * b k l)| ≤ 16 := by
  have h (a c d e : I) : |b a c * b d e| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_mul (hb a c) (hb d e) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [abs_mul]
  have hs := (abs_sub _ _).trans (add_le_add (h i k j l) (h i j k l))
  exact (mul_le_mul hv hs (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem variation_pointwise_bound (w : Q) (X : Tensor R)
    (hq : ∀ i j k, chart.d k ((g w).q i j) = 0) (x : Point)
    (hb : ∀ i j, |eval x ((g w).b i j)| ≤ 2) (hv : |eval x (g w).v| ≤ 2) :
    (eval x (variation w X))^2 ≤ 20736 *
      eval x (∑ i : I, ∑ j : I, pair (dT chart i (dT chart j X)) (dT chart i (dT chart j X))) := by
  let b : Tensor ℝ := fun i j => eval x ((g w).b i j)
  let H : I → I → Tensor ℝ := fun i j k l => eval x (chart.d i (chart.d j (X k l)))
  have h := contraction_bound
    (fun i j k l => eval x (g w).v * (b i k * b j l - b i j * b k l)) H
    (coefficient_bound (b := b) hb hv)
  rw [variation_hessian w X hq]
  simpa only [map_mul,map_sub,map_sum,pair,dT,mul_sum,← mul_assoc,← pow_two,b,H] using h

theorem variation_estimate (w : Q) (X : Tensor R)
    (hq : ∀ i j k, chart.d k ((g w).q i j) = 0)
    (hb : ∀ x i j, |eval x ((g w).b i j)| ≤ 2)
    (hv : ∀ x, |eval x (g w).v| ≤ 2) :
    avg ((variation w X)^2) ≤ 20736 *
      (∑ i : I, ∑ j : I, avg (pair (dT chart i (dT chart j X)) (dT chart i (dT chart j X)))) := by
  have h : avg ((variation w X)^2) ≤ avg ((20736:ℝ) •
      ∑ i : I, ∑ j : I, pair (dT chart i (dT chart j X)) (dT chart i (dT chart j X))) := by
    apply LatticeGauge.compare
    intro x
    rw [map_pow,map_smul,smul_eq_mul]
    exact variation_pointwise_bound w X hq x (hb x) (hv x)
  simpa only [map_smul,map_sum,smul_eq_mul] using h

theorem variation_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : Q) (X : Tensor R),
      (∀ i j k, chart.d k ((g w).q i j) = 0) →
      (∀ x i j, |eval x ((g w).b i j)| ≤ 2) →
      (∀ x, |eval x (g w).v| ≤ 2) →
      avg ((variation w X)^2) ≤ C *
        (∑ i : I, ∑ j : I, avg (pair (dT chart i (dT chart j X)) (dT chart i (dT chart j X)))) :=
  ⟨20736,by norm_num,variation_estimate⟩

#print axioms variation_jet
#print axioms avg_variation
#print axioms variation_zero
#print axioms variation_hessian
#print axioms variation_pointwise_bound
#print axioms variation_estimate
#print axioms variation_bound
end ADM.Quantum.TorusStaticRic

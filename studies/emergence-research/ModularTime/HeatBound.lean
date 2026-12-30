import ModularTime.HeatWindow

/-! Dimension-independent norm estimate for a heat-damped phase signal.
The responses at each auxiliary real time form a contraction in the
weighted squared norm. No stationarity hypothesis is used. -/
namespace ModularTime.Heat
open Real Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section

variable {I : Type} [Fintype I] {a : ℝ} {t q : I → ℝ} {Q : I → ℝ → ℂ}

theorem young {g w j : ℝ} (p : 0 < w) (k : g^2 ≤ w*j) (B C y : ℝ) :
    (2*B*C) * (g*y) ≤ C^2 * w*y^2 + B^2*j := by
  apply le_of_mul_le_mul_left _ p
  linarith only [sq_nonneg (C*w*y - B*g),mul_le_mul_of_nonneg_left k (sq_nonneg B)]

theorem point (ha : 0 < a) (u : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (pos : ∀ i, 0 ≤ q i) (B C x : ℝ)
    (h : ∑ i, q i*‖Q i x‖^2 ≤ 1) :
    2*B*C * (∑ i, q i * (G a (x-t i)*‖Q i x‖)) ≤
    C^2*window a x + B^2*(∑ i, q i*major a (t i) x) := by
  have z : 0 ≤ window a x := by
    simp only [window,tail,Set.indicator,G]
    split_ifs <;> positivity
  calc
    _ ≤ C^2 * window a x * (∑ i, q i*‖Q i x‖^2) + B^2*(∑ i, q i*major a (t i) x) := by
      simp only [mul_sum,← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      obtain ⟨p,k⟩ := factorization ha (u i) x
      linarith only [mul_le_mul_of_nonneg_left (young p k B C ‖Q i x‖) (pos i)]
    _ ≤ _ := add_le_add_right (mul_le_of_le_one_right
      (mul_nonneg (sq_nonneg _) z) h) _

def flow (a t : ℝ) (f : ℝ → ℂ) (x : ℝ) := (G a (x-t):ℂ) * f x

theorem estimate (ha : 0 < a) (u : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (pos : ∀ i, 0 ≤ q i) (m : ∑ i, q i = 1)
    (h : ∀ x, ∑ i, q i*‖Q i x‖^2 ≤ 1)
    (r : ∀ i, Integrable (flow a (t i) (Q i))) (B C : ℝ) :
    2*B*C * (∑ i, q i * ∫ x, ‖flow a (t i) (Q i) x‖) ≤
    C^2*(1+√2*mass a) + B^2*mass (2*a) := by
  have k (i) (_ : i ∈ univ) : Integrable fun x => q i * ‖flow a (t i) (Q i) x‖ :=
    (r i).norm.const_mul _
  have l (i) (_ : i ∈ univ) : Integrable fun x => q i * major a (t i) x :=
    (major_int ha _).const_mul _
  have w (x : ℝ) :
      2*B*C * (∑ i, q i * ‖flow a (t i) (Q i) x‖) ≤
      C^2 * window a x + B^2 * (∑ i, q i*major a (t i) x) := by
    simp only [flow,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (G_pos _ _)]
    exact point ha u pos B C x (h x)
  have a' := integral_mono ((integrable_finset_sum _ k).const_mul (2*B*C))
    (((window_int ha).const_mul (C^2)).add ((integrable_finset_sum _ l).const_mul (B^2))) w
  simp only [Pi.add_apply] at a'
  rw [integral_const_mul, integral_finset_sum _ k,
    integral_add ((window_int ha).const_mul _) ((integrable_finset_sum _ l).const_mul _),
    integral_const_mul,window_mass ha,integral_const_mul] at a'
  simp only [integral_finset_sum _ l,integral_const_mul,major_mass ha,
    ← sum_mul,m,one_mul] at a'
  exact a'

theorem control (ha : 0 < a) (u : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (pos : ∀ i, 0 ≤ q i) (m : ∑ i, q i = 1)
    (h : ∀ x, ∑ i, q i*‖Q i x‖^2 ≤ 1)
    (r : ∀ i, Integrable (flow a (t i) (Q i))) {S : ℂ}
    (e : ∑ i, (q i:ℂ) * (∫ x, flow a (t i) (Q i) x) = (mass a:ℂ) * S) :
    ‖S‖^2 ≤ volumeFactor a := by
  have b := norm_sum_le univ (fun i => (q i:ℂ) * (∫ x, flow a (t i) (Q i) x))
  rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mass_pos ha)] at b
  have z : mass a * ‖S‖ ≤ ∑ i, q i * ∫ x, ‖flow a (t i) (Q i) x‖ := by
    refine b.trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pos i)]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (pos _)
  have p := mass_pos ha
  have v := mass_pos (by positivity : 0 < 2*a)
  have y := estimate ha u pos m h r (mass a*‖S‖) (mass (2*a))
  have j := (mul_le_mul_of_nonneg_left z (by positivity :
    0 ≤ 2*(mass a*‖S‖)*mass (2*a))).trans y
  apply (le_div_iff₀ (by positivity : 0 < mass a ^ 2)).mpr
  apply le_of_mul_le_mul_left _ v
  linarith only [j]

end
end ModularTime.Heat

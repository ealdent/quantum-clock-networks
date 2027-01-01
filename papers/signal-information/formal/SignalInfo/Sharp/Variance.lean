import SignalInfo.Sharp.VarianceIntegral

/-! # A finite variance bound for relative entropy

Complete a square along the mixture of two distributions to obtain the
variance denominator of Nishiyama and Sason, Eq. (185). The estimate uses
no spectral restriction on the measured variable. -/
noncomputable section
namespace SignalRead.Sharp
open Finset MeasureTheory

variable {E : Type} [Fintype E] {P Q x : E → ℝ} {a m t : ℝ}

private theorem slopeSquare {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (y : ℝ) :
    t*(2*(p-q)*y - blend p q t*y^2) ≤ rateSlope p q t := by
  rw [slopeInterior ht.1]
  have l := mul_nonneg (sub_nonneg.mpr ht.2.le) hp
  have r := mul_nonneg ht.1.le hq
  rcases (add_nonneg l r).eq_or_lt with h|h
  · have e : p = 0 := (mul_eq_zero.mp (show (1-t)*p = 0 by linarith)).resolve_left
      (sub_pos.mpr ht.2).ne'
    have f : q = 0 := (mul_eq_zero.mp (show t*q = 0 by linarith)).resolve_left ht.1.ne'
    simp [e,f,blend]
  apply (le_div_iff₀ (show 0 < blend p q t from h)).mpr
  have z := mul_nonneg ht.1.le (sq_nonneg (p-q-blend p q t*y))
  linarith only [z]

theorem varianceAt (sp : ∑ i, P i = 1) (ep : ∑ i, P i*x i = a) (u : ℝ) :
    ∑ i, P i*(x i-u)^2 = (∑ i, P i*(x i)^2) - a^2 + (a-u)^2 := by
  calc
    _ = ∑ i, (P i*(x i)^2 - (P i*x i)*(2*u) + P i*u^2) :=
      sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,sp,ep]; ring

/-- Variance of the mixture about its own mean. The two within-distribution
variances occur with weights 1-t and t in this order. -/
theorem mixtureVariance (sp : ∑ i, P i = 1) (sq : ∑ i, Q i = 1)
    (ep : ∑ i, P i*x i = a) (eq : ∑ i, Q i*x i = m) (t : ℝ) :
    ∑ i, blend (P i) (Q i) t * (x i - blend a m t)^2 =
      blend ((∑ i, P i*(x i)^2)-a^2) ((∑ i, Q i*(x i)^2)-m^2) t +
        t*(1-t)*(a-m)^2 := by
  let u := blend a m t
  calc
    _ = (1-t)*(∑ i, P i*(x i-u)^2) + t*(∑ i, Q i*(x i-u)^2) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by unfold u blend; ring
    _ = _ := by rw [varianceAt sp ep,varianceAt sq eq]; unfold u blend; ring

/-- The variational form avoids division by a zero variance. -/
theorem varianceTest (hp : ∀ i, 0 ≤ P i) (hq : ∀ i, 0 ≤ Q i)
    (sp : ∑ i, P i = 1) (sq : ∑ i, Q i = 1)
    (ep : ∑ i, P i*x i = a) (eq : ∑ i, Q i*x i = m)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (k : ℝ) :
    t*(2*k*(a-m)-k^2*(blend ((∑ i, P i*(x i)^2)-a^2)
      ((∑ i, Q i*(x i)^2)-m^2) t + t*(1-t)*(a-m)^2)) ≤
      ∑ i, rateSlope (P i) (Q i) t := by
  let u := blend a m t
  have delta : ∑ i, (P i-Q i)*(x i-u) = a-m := by
    simp only [sub_mul,mul_sub,sum_sub_distrib,← sum_mul,ep,eq,sp,sq]
    ring
  rw [← mixtureVariance sp sq ep eq]
  calc
    _ = ∑ i, t*(2*(P i-Q i)*(k*(x i-u))-blend (P i) (Q i) t*(k*(x i-u))^2) := by
      rw [← delta,mul_sum,mul_sum,← sum_sub_distrib,mul_sum]
      exact sum_congr rfl fun _ _ => by unfold u; ring
    _ ≤ _ := sum_le_sum fun i _ => slopeSquare (hp i) (hq i) ht _

theorem varianceSlope (hp : ∀ i, 0 ≤ P i) (hq : ∀ i, 0 ≤ Q i)
    (sp : ∑ i, P i = 1) (sq : ∑ i, Q i = 1)
    (ep : ∑ i, P i*x i = a) (eq : ∑ i, Q i*x i = m)
    (vp : ∑ i, P i*(x i)^2 ≤ a) (vq : ∑ i, Q i*(x i)^2 ≤ m)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hm : m ∈ Set.Ioo (0:ℝ) 1)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    binarySlope a m t ≤ ∑ i, rateSlope (P i) (Q i) t := by
  let u := blend a m t
  have hu : 0 < u := add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr ht.2.le) ha.1) (mul_pos ht.1 hm.1)
  have lu : 0 < 1-u := by
    have h := add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr ht.2.le) (sub_nonneg.mpr ha.2))
      (mul_pos ht.1 (sub_pos.mpr hm.2))
    unfold u blend
    linarith
  let k := (a-m)/(u*(1-u))
  have upper : blend ((∑ i, P i*(x i)^2)-a^2) ((∑ i, Q i*(x i)^2)-m^2) t +
      t*(1-t)*(a-m)^2 ≤ u*(1-u) := by
    unfold u blend
    linarith only [mul_le_mul_of_nonneg_left vp (sub_nonneg.mpr ht.2.le),
      mul_le_mul_of_nonneg_left vq ht.1.le]
  refine le_trans ?_ (varianceTest hp hq sp sq ep eq ht k)
  rw [binarySlopeFormula ha hm ⟨ht.1,ht.2.le⟩]
  calc
    _ = t*(2*k*(a-m)-k^2*(u*(1-u))) := by
      change t*(a-m)^2 / (u*(1-u)) = _
      unfold k
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_left upper (sq_nonneg k)) _) ht.1.le

/-- Integrate the variance comparison, with all endpoints and vanishing
outcomes allowed subject to support of P in Q. -/
theorem varianceIntegral (hp : ∀ i, 0 ≤ P i) (hq : ∀ i, 0 ≤ Q i)
    (s : ∀ i, Q i = 0 → P i = 0) (sp : ∑ i, P i = 1) (sq : ∑ i, Q i = 1)
    (ep : ∑ i, P i*x i = a) (eq : ∑ i, Q i*x i = m)
    (vp : ∑ i, P i*(x i)^2 ≤ a) (vq : ∑ i, Q i*(x i)^2 ≤ m)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hm : m ∈ Set.Ioo (0:ℝ) 1) :
    rel a m + rel (1-a) (1-m) ≤ ∑ i, rel (P i) (Q i) := by
  have c : ContinuousOn (fun t => ∑ i, rateSlope (P i) (Q i) t) (Set.uIcc 0 1) :=
    continuousOn_finset_sum _ fun i _ => slopeContinuous (hp i) (hq i) (s i)
  rw [← slopeSumIntegral hp hq s sp sq,← binaryIntegral ha hm]
  exact intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (binarySlopeContinuous ha hm).intervalIntegrable c.intervalIntegrable
      fun _ ht => varianceSlope hp hq sp sq ep eq vp vq ha hm ht

variable {n : ℕ}

theorem binaryCost (hn : 2 ≤ n) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    rel a (1/n) + rel (1-a) (1-1/n) = Real.log n - h n a := by
  have p : 0 < (n:ℝ) := by positivity
  have z := sub_pos.mpr (size hn)
  have d : 1 - 1/(n:ℝ) = ((n:ℝ)-1)/n := by field_simp
  have r : ((n:ℝ)-1)*rest n a = 1-a := mul_div_cancel₀ _ z.ne'
  rw [d,rel,rel,h,← mul_assoc _ (rest n a),r,Real.log_div one_ne_zero p.ne',
    Real.log_one,Real.log_div z.ne' p.ne']
  rcases ha.2.eq_or_lt with e|l
  · simp [e]
  rw [rest,Real.log_div (sub_pos.mpr l).ne' z.ne']
  ring

end SignalRead.Sharp

import SplitConfQuantumBase

/-! # Weighted packet sums, normalization and response -/
noncomputable section
namespace ADM.Split.FlatPair.Conformal
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

variable {n : ℕ}

/-- This normalization makes the squared norm exactly the grid mean of ψ². -/
def weighted (ψ : R) (n : ℕ) : Finite.Space :=
  ((Real.sqrt (count n) * count n : ℝ) : ℂ)⁻¹ •
    ∑ x : Cell n, (sample n ψ x : ℂ) • Finite.embed (packet x)

/-- Unit norm whenever the discrete test field is nonzero and n ≥ 20. -/
def unit (ψ : R) (n : ℕ) : Finite.Space :=
  ((Real.sqrt (normMean ψ n)) : ℂ)⁻¹ • weighted ψ n

private theorem scale_ne (n : ℕ) : ((Real.sqrt (count n) * count n : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (mul_pos (Real.sqrt_pos.mpr (count_pos n)) (count_pos n)).ne'

theorem weighted_inner (ψ : R) (n : ℕ) (v : Finite.Space) :
    ((Real.sqrt (count n) * count n : ℝ) : ℂ) * ⟪weighted ψ n, v⟫_ℂ =
      ∑ x : Cell n, (sample n ψ x : ℂ) * ⟪Finite.embed (packet x), v⟫_ℂ := by
  rw [weighted, inner_smul_left, map_inv₀, Complex.conj_ofReal,
    mul_inv_cancel_left₀ (scale_ne n), sum_inner]
  simp only [inner_smul_left, Complex.conj_ofReal]

theorem weighted_packet (hn : 20 ≤ n) (ψ : R) (x : Cell n) :
    ⟪weighted ψ n, Finite.embed (packet x)⟫_ℂ = ((sample n ψ x * Real.sqrt (count n) : ℝ) : ℂ) := by
  apply mul_left_cancel₀ (scale_ne n)
  rw [weighted_inner]
  simp only [Finite.realizes.inner, packet_gram hn, mul_ite, mul_zero, sum_ite_eq', mem_univ,
    ↓reduceIte, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  linear_combination -sample n ψ x * count n * (Real.sq_sqrt (count_pos n).le)

theorem weighted_norm_sq (hn : 20 ≤ n) (ψ : R) : ‖weighted ψ n‖^2 = normMean ψ n := by
  have h : ⟪weighted ψ n, weighted ψ n⟫_ℂ = (normMean ψ n : ℂ) := by
    nth_rw 2 [weighted]
    rw [inner_smul_right, inner_sum]
    simp only [inner_smul_right, weighted_packet hn, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    apply congrArg Complex.ofReal
    rw [normMean, mean_eq]
    calc
      _ = (Real.sqrt (count n) * count n)⁻¹ *
          (Real.sqrt (count n) * ∑ x, sample n ψ x ^ 2) := by
        apply congrArg ((Real.sqrt (count n) * count n)⁻¹ * ·)
        rw [Finset.mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by
        have hc := count_pos n
        have hs := Real.sqrt_pos.mpr hc
        field_simp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h]
  rfl

theorem unit_norm (hn : 20 ≤ n) {ψ : R} (hp : 0 < normMean ψ n) : ‖unit ψ n‖ = 1 := by
  have hw : Real.sqrt (normMean ψ n) = ‖weighted ψ n‖ := by
    rw [← weighted_norm_sq hn, Real.sqrt_sq (norm_nonneg _)]
  rw [unit, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), ← hw, inv_mul_cancel₀ (Real.sqrt_pos.mpr hp).ne']

theorem weighted_silent (ψ : R) {b : Finite.Space} (hb : Silent n b) :
    ⟪weighted ψ n, b⟫_ℂ = 0 := by
  apply mul_left_cancel₀ (scale_ne n)
  rw [weighted_inner, mul_zero]
  exact sum_eq_zero fun x _ => by rw [hb x, mul_zero]

theorem weighted_response (hn : 20 ≤ n) {w : R} {z : Raw n} (hz : AtMetric w z)
    (f ψ : R) (d : ℝ) :
    ⟪weighted ψ n, Finite.embed (displaced f z d 1)⟫_ℂ =
      ((prefactor / 2 * crossMean w f ψ n * cost n d : ℝ) : ℂ) := by
  have hc : crossMean w f ψ n = (count n)⁻¹ * ∑ x, sample n ψ x * signal w f x := mean_eq _ _
  apply mul_left_cancel₀ (scale_ne n)
  rw [weighted_inner, hc]
  simp only [Finite.realizes.inner, packet_response hn hz, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum]
  apply congrArg Complex.ofReal
  calc
    _ = Real.sqrt (count n) * (prefactor * cost n d) / 2 *
        ∑ x, sample n ψ x * signal w f x := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      have hc' := count_pos n
      field_simp

def coefficient (w f : R) (n : ℕ) : ℝ :=
  (Real.sqrt (normMean (f * w^6) n))⁻¹ * (prefactor / 2 * crossMean w f (f * w^6) n)

theorem unit_response (hn : 20 ≤ n) {w : R} {z : Raw n} (hz : AtMetric w z)
    (f : R) (d : ℝ) {b : Finite.Space} (hb : Silent n b) :
    ⟪unit (f * w^6) n, Finite.embed (displaced f z d 1) - b⟫_ℂ =
      ((coefficient w f n * cost n d : ℝ) : ℂ) := by
  rw [unit, inner_smul_left, inner_sub_right, weighted_silent _ hb, sub_zero,
    weighted_response hn hz, map_inv₀, Complex.conj_ofReal, coefficient,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_assoc]

#print axioms weighted
#print axioms unit
#print axioms weighted_inner
#print axioms weighted_packet
#print axioms weighted_norm_sq
#print axioms unit_norm
#print axioms weighted_silent
#print axioms weighted_response
#print axioms coefficient
#print axioms unit_response

end ADM.Split.FlatPair.Conformal

import SplitFlatKinResponse

/-! # Two independent traceless directions at every site -/
noncomputable section
namespace ADM.Split.FlatPair.Kin
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped ComplexConjugate
open scoped BigOperators Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}


private def a : Vec ℝ := ![0, 1, -1]
private def b : Vec ℝ := ![-2, 1, 1]

private theorem tra : ∑ i, a i = 0 := by norm_num [Fin.sum_univ_succ, a]
private theorem trb : ∑ i, b i = 0 := by norm_num [Fin.sum_univ_succ, b]
private theorem aa : pair a a = 2 := by norm_num [pair, Fin.sum_univ_succ, a]
private theorem bb : pair b b = 6 := by norm_num [pair, Fin.sum_univ_succ, b]
private theorem ab : pair a b = 0 := by norm_num [pair, Fin.sum_univ_succ, a, b]
private theorem ba : pair b a = 0 := by norm_num [pair, Fin.sum_univ_succ, a, b]

/-- The two centered squares receive equal weight after normalization. -/
def probe (x : Cell n) : Repeat.State :=
  (3 : ℂ) • (square x a 1) + square x b 1

theorem probe_gram (x y : Cell n) :
    Grid.gram (probe x) (probe y) = if x = y then (6 * (count n:ℂ))^2 else 0 := by
  simp only [probe, Grid.gram_add_left, Grid.gram_add_right, Grid.gram_smul_left,
    Grid.gram_smul_right, map_ofNat, square_gram, aa, ab, ba, bb, Complex.ofReal_ofNat,
    Complex.ofReal_zero]
  split <;> ring

theorem probe_zero (x : Cell n) : Grid.gram (probe x) 1 = 0 := by
  simp only [probe, Grid.gram_add_left, Grid.gram_smul_left, square_zero, mul_zero, zero_add]

theorem probe_response (x : Cell n) (d : ℝ) :
    (Grid.gram (probe x) (value n d kinetic)).re = -(6 * count n) * d^2 := by
  simp only [probe, Grid.gram_add_left, Grid.gram_smul_left, map_ofNat, Complex.add_re,
    Complex.mul_re, square_response x a d tra, square_response x b d trb, aa, bb]
  norm_num
  ring

theorem probe_orthonormal (n : ℕ) :
    Orthonormal ℂ (fun x : Cell n => ((6 * count n : ℝ):ℂ)⁻¹ • Finite.embed (probe x)) := by
  rw [orthonormal_iff_ite]
  intro x y
  rw [inner_smul_left, inner_smul_right, Finite.realizes.inner, probe_gram,
    map_inv₀, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hc : 6 * (count n : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (count_pos n).ne')
  split
  · rw [pow_two, inv_mul_cancel_left₀ hc, inv_mul_cancel₀ hc]
  · rw [mul_zero, mul_zero]

theorem probe_le (v : Repeat.State) (d : ℝ)
    (hv : ∀ x : Cell n, (Grid.gram (probe x) v).re = -(6 * count n) * d^2) :
    d^2 * Real.sqrt (count n) ≤ ‖Finite.embed v‖ := by
  have hc := count_pos n
  have he := (probe_orthonormal n).sum_inner_products_le (s := univ) (Finite.embed v)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  apply le_trans _ he
  calc
    _ = ∑ _x : Cell n, (d^2)^2 := by
      rw [sum_const, card_univ, nsmul_eq_mul, card_site, mul_pow, Real.sq_sqrt hc.le, mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      rw [inner_smul_left, map_inv₀, Complex.conj_ofReal, Finite.realizes.inner, norm_mul,
        norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 6 * count n)]
      apply pow_le_pow_left₀ (sq_nonneg _) _ 2
      rw [le_inv_mul_iff₀ (by positivity)]
      simpa only [hv, neg_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 6 * count n * d^2)]
        using Complex.abs_re_le_norm (Grid.gram (probe x) v)

#print axioms probe
#print axioms probe_gram
#print axioms probe_zero
#print axioms probe_response
#print axioms probe_orthonormal
#print axioms probe_le

end ADM.Split.FlatPair.Kin

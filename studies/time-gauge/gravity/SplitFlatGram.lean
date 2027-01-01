import SplitFlatGramPacket
import SplitCap
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! # Bessel bound from all translated two-particle tests -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}

open scoped ComplexConjugate

theorem packet_orthonormal (hn : 20 ≤ n) :
    Orthonormal ℂ (fun x : Cell n => (count n : ℂ)⁻¹ • Finite.embed (packet x)) := by
  rw [orthonormal_iff_ite]
  intro x y
  rw [inner_smul_left, inner_smul_right, Finite.realizes.inner, packet_gram hn,
    map_inv₀, Complex.conj_ofReal]
  have hc := Complex.ofReal_ne_zero.mpr (count_pos n).ne'
  split
  · rw [pow_two, inv_mul_cancel_left₀ hc, inv_mul_cancel₀ hc]
  · rw [mul_zero, mul_zero]

/-- Arbitrary Hilbert-space sections and unequal projection coefficients are allowed. -/
theorem packet_bessel (hn : 20 ≤ n) (v : Finite.Space) :
    (∑ x : Cell n, ‖⟪Finite.embed (packet x), v⟫_ℂ‖^2) ≤ (count n)^2 * ‖v‖^2 := by
  have h := (packet_orthonormal hn).sum_inner_products_le (s := univ) v
  simp only [inner_smul_left, map_inv₀, Complex.conj_ofReal, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (count_pos n), mul_pow, inv_pow] at h
  rw [← Finset.mul_sum] at h
  exact (inv_mul_le_iff₀ (pow_pos (count_pos n) 2)).mp h

theorem packet_bound (hn : 20 ≤ n) (v : Repeat.State) (b : ℝ)
    (h : ∀ x : Cell n, Grid.gram (packet x) v = (b : ℂ)) :
    b^2 ≤ count n * ‖Finite.embed v‖^2 := by
  have k := packet_bessel hn (Finite.embed v)
  simp only [Finite.realizes.inner, h, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at k
  rw [card_site, pow_two (count n), mul_assoc] at k
  exact (mul_le_mul_iff_right₀ (count_pos n)).mp k

#print axioms packet_orthonormal
#print axioms packet_bessel
#print axioms packet_bound

end ADM.Split.FlatPair

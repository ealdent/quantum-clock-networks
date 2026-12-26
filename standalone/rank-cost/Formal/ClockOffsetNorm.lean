import Formal.ClockOffsetCeiling

/-!
A positive Hermitian operator whose quadratic form is
bounded by L has operator norm at most L. Equality
on a nonzero vector gives an eigenvector at L.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {D R : Type} [Fintype D] [Fintype R]

open Selection

variable (K : Operator D) (L : ℝ)
variable (s : SymmetricOp K) (h : 0 < L) (p : ∀ x, 0 ≤ (dot x (K x)).re)
variable (b : ∀ x, (dot x (K x)).re ≤ L * weight x) (x : D → ℂ)
include s h p b

theorem bounded_square : weight (K x) ≤ L * (dot x (K x)).re := by
  have r := p (K x-(L:ℂ) • x)
  have g : dot (K x-(L:ℂ) • x) (K (K x-(L:ℂ) • x)) =
      dot (K x) (K (K x)) - 2*(L:ℂ)*↑(weight (K x)) + (L:ℂ)^2 * dot x (K x) := by
    simp only [map_sub,map_smul,dot_sub_r,dot_sub_l,dot_scale_l,dot_scale_r,
      Complex.conj_ofReal,s x (K x),dot_self]
    ring
  rw [g,Complex.add_re,Complex.sub_re,← Complex.ofReal_pow,Complex.re_ofReal_mul,
    show 2*(L:ℂ)*↑(weight (K x)) = ↑(2*L*weight (K x)) by push_cast;rfl,Complex.ofReal_re] at r
  apply le_of_mul_le_mul_left _ h
  linarith only [r,b (K x)]

theorem norm_ceiling : weight (K x) ≤ L^2 * weight x := by
  linarith only [bounded_square K L s h p b x,mul_le_mul_of_nonneg_left (b x) h.le]

omit h p b in
theorem shifted_weight : weight (K x-(L:ℂ) • x) =
    weight (K x)-2*L*(dot x (K x)).re+L^2*weight x := by
    apply Complex.ofReal_injective
    simp only [← dot_self,dot_sub_l,dot_sub_r,dot_scale_l,dot_scale_r,Complex.conj_ofReal,
      Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    rw [← s x x,Complex.re_eq_add_conj,dual,← s x x]
    ring

theorem at_ceiling (e : (dot x (K x)).re = L * weight x) : Eigen K L x := by
  rw [Eigen,← sub_eq_zero,← weight_zero]
  refine le_antisymm ?_ (weight_nn _)
  rw [shifted_weight K L s x,e]
  linarith only [norm_ceiling K L s h p b x]

end ClockNetwork.Offset

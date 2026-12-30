import ModularTime.CayleyStep

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Evolution
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {D C L : H →L[ℂ] H} {k : ℝ}
namespace Leg

/-- Weighted bound from the two leg inequalities via the Cayley transform.
No assumption of a spectral gap uniform across the bands. -/
theorem anticommutator (h : Leg D C L k) (b : Band L) :
    controls b.S (D-C) b.q k := by
  have a : controls b.S D b.q 2 := crude (by norm_num) h.boundedD b.low
  have c : controls b.S C b.q 2 := crude (by norm_num) h.boundedC b.low
  refine bootstrap (fun x hx => (sq_nonneg _).trans (b.low x hx)) (a.minus c) ?_
  intro u hu t
  have p := sub_pos.mpr hu
  refine ⟨u - (u-k) / b.B, sub_lt_self _ (div_pos p b.pos), ?_⟩
  intro x hx y hy
  have l := h.pair b x hx y hy
  have w := t _ (b.stay x hx) _ (b.stay y hy)
  have ds := add_le_add (h.decrease b x hx) (h.decrease b y hy)
  have f := mul_le_mul_of_nonneg_left ds p.le
  simp only [div_eq_mul_inv] at f ⊢
  linarith

/-- Moving a square of the leg to the input needs only one of the two errors. -/
theorem move (h : Leg D C L k) (x y : H) :
    2*‖⟪x,D (L (L y))⟫_ℂ‖ ≤ 2*‖⟪L x,D (L y)⟫_ℂ‖ +
      2*‖⟪L x,(D-C) (L y)⟫_ℂ‖ + k*(‖x‖^2+‖y‖^2) := by
  have e := (norm_inner_le_norm (𝕜 := ℂ) x (D (L (L y)) - L (C (L y)))).trans
    (mul_le_mul_of_nonneg_left ((h.first _).trans
      (mul_le_mul_of_nonneg_left (h.contraction y) h.k0)) (norm_nonneg _))
  rw [inner_sub_right, ← h.symmetric] at e
  rw [ContinuousLinearMap.sub_apply,inner_sub_right]
  linarith [norm_sub_norm_le ⟪x,D (L (L y))⟫_ℂ ⟪L x,C (L y)⟫_ℂ,
    norm_sub_norm_le ⟪L x,C (L y)⟫_ℂ ⟪L x,D (L y)⟫_ℂ,
    norm_sub_rev ⟪L x,C (L y)⟫_ℂ ⟪L x,D (L y)⟫_ℂ,
    mul_nonneg h.k0 (sq_nonneg (‖x‖-‖y‖))]

end Leg

end ModularTime.Comparison.Evolution
end

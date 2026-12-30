import ModularTime.FormBound

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Evolution
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Ground leg and the two defects obtained by taking the first leg of the
leakage and of the adjoint leakage. D = M - I and C = G - I. -/
structure Leg (D C L : H →L[ℂ] H) (k : ℝ) : Prop where
  k0 : 0 ≤ k
  boundedD : ∀ x, ‖D x‖ ≤ 2*‖x‖
  boundedC : ∀ x, ‖C x‖ ≤ 2*‖x‖
  contraction : ∀ x, ‖L x‖ ≤ ‖x‖
  symmetric : ∀ x y, ⟪L x,y⟫_ℂ = ⟪x,L y⟫_ℂ
  first : ∀ x, ‖D (L x) - L (C x)‖ ≤ k * ‖x‖
  second : ∀ x, ‖L (D x) - C (L x)‖ ≤ k * ‖x‖

/-- On a finite energy band, use J=(I+L)⁻¹, T=(I-L)J,
and q(x) the squared norm of L^(-1/2) x. -/
structure Band (L : H →L[ℂ] H) where
  S : Set H
  J : H → H
  T : H → H
  q : H → ℝ
  B : ℝ
  pos : 0 < B
  low : ∀ x ∈ S, ‖x‖^2 ≤ q x
  high : ∀ x ∈ S, q x ≤ B * ‖x‖^2
  stay : ∀ x ∈ S, T x ∈ S
  left : ∀ x ∈ S, J x + L (J x) = x
  right : ∀ x ∈ S, J x - L (J x) = T x
  change : ∀ x ∈ S, q x - q (T x) = 4 * ‖J x‖^2
  leg : ∀ x ∈ S, L x ∈ S
  dissipate : ∀ x ∈ S, q (L x) ≤ ‖x‖^2

variable {D C L : H →L[ℂ] H} {k : ℝ}
namespace Leg

theorem error (h : Leg D C L k) (x : H) :
    ‖(D-C) (L x) + L ((D-C) x)‖ ≤ (2*k)*‖x‖ := by
  rw [show (D-C) (L x) + L ((D-C) x) =
      (D (L x) - L (C x)) + (L (D x) - C (L x)) by
    simp only [ContinuousLinearMap.sub_apply,map_sub]; abel]
  exact (norm_add_le _ _).trans (by linarith [h.first x,h.second x])

theorem identity (h : Leg D C L k) (F : H →L[ℂ] H) (x y : H) :
    ⟪x+L x,F (y+L y)⟫_ℂ - ⟪x-L x,F (y-L y)⟫_ℂ =
      2 * ⟪x, F (L y) + L (F y)⟫_ℂ := by
  simp only [map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,
    inner_sub_right,h.symmetric]
  ring

theorem pair (h : Leg D C L k) (b : Band L) (x : H) (hx : x ∈ b.S)
    (y : H) (hy : y ∈ b.S) :
    2 * ‖⟪x,(D-C) y⟫_ℂ‖ ≤ 2 * ‖⟪b.T x,(D-C) (b.T y)⟫_ℂ‖ +
      k * (b.q x + b.q y - (b.q (b.T x) + b.q (b.T y))) := by
  have j := h.identity (D-C) (b.J x) (b.J y)
  rw [b.left x hx,b.left y hy,b.right x hx,b.right y hy] at j
  have f := norm_sub_norm_le ⟪x,(D-C) y⟫_ℂ ⟪b.T x,(D-C) (b.T y)⟫_ℂ
  rw [j,norm_mul,Complex.norm_ofNat] at f
  have w := (norm_inner_le_norm (𝕜 := ℂ) (b.J x)
    ((D-C) (L (b.J y)) + L ((D-C) (b.J y)))).trans
      (mul_le_mul_of_nonneg_left (h.error _) (norm_nonneg _))
  linarith [congrArg (fun t => k*t) (b.change x hx),
    congrArg (fun t => k*t) (b.change y hy),mul_nonneg h.k0 (sq_nonneg (‖b.J x‖-‖b.J y‖))]

theorem decrease (h : Leg D C L k) (b : Band L) (x : H) (hx : x ∈ b.S) :
    b.q x / b.B ≤ b.q x - b.q (b.T x) := by
  have r : ‖x‖ ≤ 2*‖b.J x‖ := by
    calc
      _ = ‖b.J x + L (b.J x)‖ := by rw [b.left x hx]
      _ ≤ ‖b.J x‖+‖L (b.J x)‖ := norm_add_le _ _
      _ ≤ 2*‖b.J x‖ := by linarith [h.contraction (b.J x)]
  rw [b.change x hx]
  have d := (div_le_iff₀ b.pos).mpr
    (show b.q x ≤ ‖x‖^2*b.B by rw [mul_comm];exact b.high x hx)
  exact d.trans (by nlinarith [norm_nonneg x])

end Leg

end ModularTime.Comparison.Evolution
end

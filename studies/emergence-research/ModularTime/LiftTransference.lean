import ModularTime.CayleyBound

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Evolution
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Slice identities on a bounded energy band. In the first tensor term,
resolve the second factor in an orthonormal basis, acting on the first
argument by the adjoint unitary. In the second, resolve the first factor.
Combine the two sets of indices. The two cost sums are the split weights. -/
structure Slices (S : Set H) (D C : H →L[ℂ] H) (w p : H → ℝ) where
  left : ℕ → H → H
  right : ℕ → H → H
  left_mem : ∀ x ∈ S, ∀ n, left n x ∈ S
  right_mem : ∀ x ∈ S, ∀ n, right n x ∈ S
  cost_left : ∀ x ∈ S, HasSum (fun n => w (left n x)) (p x)
  cost_right : ∀ x ∈ S, HasSum (fun n => w (right n x)) (p x)
  recover : ∀ x ∈ S, ∀ y ∈ S, HasSum (fun n =>
    ⟪left n x,D (right n y)⟫_ℂ) ⟪x,C y⟫_ℂ

variable {D C L : H →L[ℂ] H} {S : Set H} {w p : H → ℝ} {u : ℝ}

theorem Slices.transfer (t : Slices S D C w p) (h : controls S D w u) :
    controls S C p u := by
  intro x hx y hy
  have aux := ((t.cost_left x hx).add (t.cost_right y hy)).mul_left (u / 2)
  have f := (t.recover x hx y hy).norm_le_of_bounded aux
    (fun n => by linarith [h _ (t.left_mem x hx n) _ (t.right_mem y hy n)])
  linarith

/-- Compression to the upper part of the band. D₀ is the compression
and C₀ is the split lift of D₀. The constants B and W can grow arbitrarily
with the band. Only the coefficient in 'gap' persists in the conclusion. -/
structure High (D C : H →L[ℂ] H) (b : Band L) (r : ℝ) where
  r0 : 0 ≤ r
  D₀ : H →L[ℂ] H
  C₀ : H →L[ℂ] H
  smallD : ∀ x, ‖(D-D₀) x‖ ≤ r * ‖x‖
  smallC : ∀ x, ‖(C-C₀) x‖ ≤ (2*r) * ‖x‖
  upper : Set H
  subset : upper ⊆ b.S
  cut : H → H
  in_band : ∀ x ∈ b.S, cut x ∈ upper
  support : ∀ x ∈ b.S, ∀ y ∈ b.S, ⟪x,D₀ y⟫_ℂ = ⟪cut x,D₀ (cut y)⟫_ℂ
  w : H → ℝ
  p : H → ℝ
  W : ℝ
  pos : 0 < W
  floor : ∀ x ∈ upper, ‖x‖^2 ≤ w x
  ceiling : ∀ x ∈ upper, w x ≤ W * b.q x
  price : ∀ x ∈ b.S, w (cut (L x)) ≤ ‖x‖^2
  gap : ∀ x ∈ upper, b.q x ≤ 6 * (w x - p x)
  split : Slices upper D₀ C₀ w p

end ModularTime.Comparison.Evolution
end

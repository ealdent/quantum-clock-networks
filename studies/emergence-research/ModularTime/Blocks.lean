import ModularTime.Pairing

/-! Two correlation matrices, identity on each diagonal block. The overlap
weights between any two blocks are doubly substochastic. -/
namespace ModularTime
open Matrix Finset
open scoped ComplexOrder
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

theorem bessel {M : Matrix J J ℂ} (h : M.PosSemidef)
    (p : J) (hp : M p p = 1) (f : I → J)
    (hf : ∀ i j, M (f i) (f j) = if i = j then 1 else 0) :
    ∑ i, ‖M p (f i)‖ ^ 2 ≤ 1 := by
  let g : Option I → J := fun o => o.elim p f
  let v : Option I → ℂ := fun o => o.elim 1 (fun i => -M (f i) p)
  let A := M.submatrix g g
  have low (i : I) : (A *ᵥ v) (some i) = 0 := by
    simp [A, mulVec, dotProduct, Fintype.sum_option, v, g, hf, ite_mul]
  have prod (i : I) : M p (f i) * M (f i) p = (↑(‖M p (f i)‖ ^ 2) : ℂ) := by
    rw [← h.isHermitian.apply (f i) p, Complex.sq_norm]
    exact Complex.mul_conj _
  have top : (A *ᵥ v) none = 1 - ∑ i, (↑(‖M p (f i)‖ ^ 2) : ℂ) := by
    simp [A, mulVec, dotProduct, Fintype.sum_option, v, g, hp, prod, sub_eq_add_neg]
  have nn := (h.submatrix g).re_dotProduct_nonneg v
  change 0 ≤ (star v ⬝ᵥ A *ᵥ v).re at nn
  rw [dotProduct, Fintype.sum_option, top] at nn
  simpa [-Complex.ofReal_pow, low, v, Complex.re_sum, sub_nonneg] using nn

abbrev Block (J I : Type*) := Matrix (J × I) (J × I) ℂ

structure Seed (X : Block J I) : Prop where
  pos : X.PosSemidef
  diag : ∀ r i j, X (r,i) (r,j) = if i = j then 1 else 0

namespace Seed
variable {X Y : Block J I}

theorem row (h : Seed X) (u : J × I) (r : J) :
    ∑ j, ‖X u (r,j)‖ ^ 2 ≤ 1 :=
  bessel h.pos u (by simpa using h.diag u.1 u.2 u.2) (fun j => (r,j)) (h.diag r)

theorem flip (h : Seed X) (u v : J × I) : ‖X u v‖ = ‖X v u‖ := by
  rw [← h.pos.isHermitian.apply u v, norm_star]

theorem weights (h : Seed X) (k : Seed Y) (u : J × I) (r : J) :
    ∑ j, ‖X u (r,j)‖ * ‖Y (r,j) u‖ ≤ 1 := by
  have a := h.row u r
  have b := k.row u r
  have n : ∑ j, ‖X u (r,j)‖ * ‖Y (r,j) u‖ ≤
      ∑ j, (‖X u (r,j)‖ ^ 2 + ‖Y u (r,j)‖ ^ 2) / 2 := by
    refine sum_le_sum fun i _ => ?_
    rw [k.flip (r,i) u]
    nlinarith [sq_nonneg (‖X u (r,i)‖ - ‖Y u (r,i)‖)]
  rw [← sum_div, sum_add_distrib] at n
  linarith

end Seed
end ModularTime

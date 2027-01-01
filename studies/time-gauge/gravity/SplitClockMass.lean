import SplitClockWard

/-! # Diagonal weights and a bound on second off-diagonal terms -/
noncomputable section
namespace ADM.Split.Clock
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitWick.Grid SplitWick.Recovery
open scoped InnerProductSpace ComplexConjugate
variable {β κ : Type} {B : ℕ → Op β κ} {V : ℝ}
open Escape Hermite
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : ℕ → Type} [∀ j, NormedAddCommGroup (K j)] [∀ j, InnerProductSpace ℂ (K j)]
    {J : Poly β κ → H} {T : ∀ j, H →ₗ[ℂ] K j}

def d (V : ℝ) (X : ℕ → ∀ j, K j) (k j : ℕ) : ℝ :=
  ‖X k j‖^2 / Hermite.weight V k

def c (V : ℝ) (X : ℕ → ∀ j, K j) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k+1, j => (⟪X k j,X (k+2) j⟫_ℂ).re / (V * Hermite.weight V k)

omit [∀ j, InnerProductSpace ℂ (K j)] in
theorem d_pos (hV : 0 < V) (X : ℕ → ∀ j, K j) (k j : ℕ) : 0 ≤ d V X k j :=
  div_nonneg (sq_nonneg _) (weight_pos hV _).le

theorem cross_estimate (k : ℕ) {v w x y : ℝ} (hv : 0 < v) (hw : 0 < w) :
    x * y / (v * w) ≤ ((k:ℝ)+2) *
      (x^2/w + y^2/(((k:ℝ)+2)*v*(((k:ℝ)+1)*v*w))) := by
  have ht := sq_nonneg ((((k:ℝ)+1)*v*x) - y)
  have h := sq_nonneg ((((k:ℝ)+1)*v*x) + y)
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ (k:ℝ)+1 by positivity) (sq_nonneg (v*x))]

theorem c_bound (hV : 0 < V) (X : ℕ → ∀ j, K j) (k j : ℕ) :
    |c V X (k+1) j| ≤ ((k:ℝ)+2) * (d V X k j + d V X (k+2) j) := by
  have hw := weight_pos hV k
  rw [c,abs_div,abs_of_pos (mul_pos hV hw)]
  refine (div_le_div_of_nonneg_right
    ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)) (mul_pos hV hw).le).trans ?_
  rw [d,d,weight_succ V (k+1),weight_succ V k,Nat.cast_add,Nat.cast_one,add_assoc,
    show (1:ℝ)+1=2 by norm_num]
  exact cross_estimate _ hV hw

#print axioms d_pos
#print axioms cross_estimate
#print axioms c_bound

end ADM.Split.Clock

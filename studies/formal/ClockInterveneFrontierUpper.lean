import Formal.ClockInterveneFrontierDecompose

/-! Every basis configuration is a stationary product. Its probability bound controls every diagonal, and hence the coherent contribution of each equal-energy block. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Frontier
open Decision Decision.Internal
open scoped Classical
variable {A B X Y I J : Type}
variable [Fintype X] {α : ℝ}

def credit (G : X → ℝ) (α s : ℝ) := min 1 (count G s * α)
def curve (G : X → ℝ) (α : ℝ) : ℝ :=
  (Fintype.card X:ℝ)⁻¹ * ∑ s ∈ spectrum G, count G s * credit G α s

omit [Fintype X] in
theorem each {E : Table X} (h : Positive E) (c : diagonalLimit α E) (i j : X) :
    (E i j).re ≤ α := by
  linarith [entry_bound h i j,c i,c j,re_le_norm (E i j)]

theorem block (G : X → ℝ) (s : ℝ) {E : Table (Duo X)}
    (h : Binary E) (c : diagonalLimit α E) :
    (weight (component G s) E).re ≤ count G s * credit G α s := by
  have t := (Internal.Filter.bounds (positive G s) h).2
  rw [size] at t
  rw [credit]
  rcases le_total 1 (count G s * α) with u|u
  · rwa [min_eq_left u,mul_one]
  rw [min_eq_right u,block_weight]
  have b := sum_le_sum (s := band G s) fun (x : X) _ =>
    sum_le_sum (s := band G s) fun (y : X) _ => each h.yes c (y,y) (x,x)
  simpa only [sum_const,nsmul_eq_mul,count] using b

theorem upper (G : X → ℝ) {E : Table (Duo X)}
    (h : Binary E) (c : diagonalLimit α E) :
    (weight (cut (first G) (signal X)) E).re ≤ curve G α := by
  rw [distribution,curve]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => block G s h c)
    (by positivity)

variable [Fintype A] [Fintype B]
theorem ceiling {h : A → ℝ} {k : B → ℝ} {E : Table (Duo (A × B))}
    (e : Binary E) (g : Invariant (first (sumLaw h k)) E) (c : controls h k α E) :
    (weight (signal (A × B)) E).re ≤ curve (sumLaw h k) α := by
  rw [← invariant_read g]
  exact upper _ e (pointwise c)
end Frontier

end ClockNetwork.Intervene.Visibility

import SplitLimitRealize
import SplitLimitSymbol

/-!
Ordinary partial derivatives on the finite lattice. A site variation leaves
one inverse volume factor. The canonical bracket cancels exactly one of the
two such factors when two differentiated sums are multiplied.
-/

noncomputable section
namespace ADM.SplitLimit
open Filter Set TorusSpace
open scoped Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

variable {κ : Type} {n : ℕ}

def fields (x : Config n κ) (j : κ × Bool) (s : Site n) : ℝ := x (s,j)

def Expr.grid (e : Expr (κ × Bool)) (n : ℕ) (x : Config n κ) : ℝ :=
  e.functional (gridModel n) (fields x)

def spike (s : Site n) (u : Site n) : ℝ := if u = s then 1 else 0

theorem mean_spike (f : Site n → ℝ) (s : Site n) :
    mean n (f * spike s) = (count n)⁻¹ * f s := by
  simp [mean_eq, spike]

variable [DecidableEq κ]

private theorem fields_curve (x : Config n κ) (s : Site n) (j : κ × Bool) (t : ℝ) :
    fields (n := n) (κ := κ) (fun b => x b + t * (if b = (s,j) then 1 else 0)) =
      Expr.variation (fields x) j (spike s) t := by
  funext i u
  by_cases h : i = j <;> simp [fields, Expr.variation, spike, h]

theorem Expr.coord_derivative (e : Expr (κ × Bool)) (x : Config n κ)
    (s : Site n) (j : κ × Bool) :
    HasDerivAt (fun t : ℝ => e.grid n (fun b => x b + t * (if b = (s,j) then 1 else 0)))
      ((count n)⁻¹ * (e.euler j).value (gridModel n) (fields x) s) 0 := by
  simp only [grid, fields_curve]
  rw [← mean_spike]
  exact e.derivative (gridModel n) (grid_parts n) (fields x) j (spike s)

theorem Expr.coord_eq (e : Expr (κ × Bool)) (x : Config n κ)
    (s : Site n) (j : κ × Bool) :
    coord (e.grid n) (s,j) x = (count n)⁻¹ * (e.euler j).value (gridModel n) (fields x) s :=
  (e.coord_derivative x s j).deriv

variable [Fintype κ]

theorem Expr.grid_bracket (e f : Expr (κ × Bool)) (n : ℕ) :
    poisson (e.grid n) (f.grid n) = (e.bracket f).grid n := by
  funext x
  unfold poisson
  change _ = mean n ((e.bracket f).value (gridModel n) (fields x))
  rw [value_bracket, mean_eq]
  simp only [Finset.sum_apply, Pi.sub_apply, Pi.mul_apply, coord_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
  have h : count n ≠ 0 := (count_pos n).ne'
  field_simp

/-- Recursive lattice bracket using ordinary site derivatives at every fork. -/
def Tree.grid : Tree κ → (n : ℕ) → Config n κ → ℝ
  | .leaf e, n => e.grid n
  | .fork l r, n => poisson (l.grid n) (r.grid n)

theorem Tree.grid_expansion (t : Tree κ) (n : ℕ) :
    t.grid n = t.expansion.grid n := by
  induction t with
  | leaf e => rfl
  | fork l r hl hr => rw [grid, hl, hr, Expr.grid_bracket, expansion]

#print axioms mean_spike
#print axioms Expr.coord_derivative
#print axioms Expr.coord_eq
#print axioms Expr.grid_bracket
#print axioms Tree.grid_expansion

end ADM.SplitLimit

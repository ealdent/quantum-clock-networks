import SplitLimitFinite
import SplitLimitTorus
import SplitLimitMean

/-!
Normalized classical convergence of arbitrary fixed finite bracket trees of
stencil polynomials on the three-torus. Both sides are defined recursively
from derivatives. This also proves uniform convergence of the corresponding
rescaled coordinate derivatives.
-/

noncomputable section
namespace ADM.SplitLimit
open Filter Set TorusSpace
open scoped Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

variable {ι κ : Type}

theorem Expr.sample_value (e : Expr ι) (n : ℕ) (x : ι → R) :
    sample n (e.value (lifted n) x) = e.value (gridModel n) (fun j => sample n (x j)) := by
  induction e with
  | coeff _ | field _ => rfl
  | add _ _ h k =>
    rw [value, value, ← h, ← k]
    exact funext fun _ => map_add (eval _) _ _
  | sub _ _ h k =>
    rw [value, value, ← h, ← k]
    exact funext fun _ => map_sub (eval _) _ _
  | mul _ _ h k =>
    rw [value, value, ← h, ← k]
    exact funext fun _ => map_mul (eval _) _ _
  | step o _ h => rw [value, value, sample_act, h]

theorem Expr.jets (e : Expr ι) {X : ℕ → ι → R} {x : ι → R}
    (hx : ∀ j, Jets (fun n => X n j) (x j)) :
    Jets (fun n => e.value (lifted n) (X n)) (e.value torusModel x) := by
  induction e with
  | coeff f => exact Jets.const f
  | field j => exact hx j
  | add _ _ h k => exact h.add k
  | sub _ _ h k => exact h.sub k
  | mul _ _ h k => exact h.mul k
  | step o _ h => exact h.act o

theorem Expr.grid_restrict (e : Expr (κ × Bool)) (n : ℕ) (x : κ × Bool → R) :
    e.grid n (restrict n x) = mean n (sample n (e.value (lifted n) x)) := by
  rw [sample_value]
  rfl

variable {X : ℕ → κ × Bool → R} {x : κ × Bool → R}

theorem Expr.limit_jets (e : Expr (κ × Bool)) (hx : ∀ j, Jets (fun n => X n j) (x j)) :
    Tendsto (fun n => e.grid n (restrict n (X n))) atTop (𝓝 (e.functional torusModel x)) := by
  simp only [grid_restrict]
  exact (e.jets hx).base.mean_limit

variable [Fintype κ] [DecidableEq κ]

theorem Tree.limit_jets (t : Tree κ) (hx : ∀ j, Jets (fun n => X n j) (x j)) :
    Tendsto (fun n => t.grid n (restrict n (X n))) atTop (𝓝 (t.continuum x)) := by
  simp only [grid_expansion, continuum_expansion]
  exact t.expansion.limit_jets hx

/-- No bound on the degree or depth of the fixed tree. -/
theorem Tree.limit (t : Tree κ) (x : κ × Bool → R) :
    Tendsto (fun n => t.grid n (restrict n x)) atTop (𝓝 (t.continuum x)) :=
  t.limit_jets (X := fun _ => x) (fun j => Jets.const (x j))

theorem Tree.coord_restrict (t : Tree κ) (n : ℕ) (x : κ × Bool → R)
    (s : Site n) (j : κ × Bool) :
    count n * coord (t.grid n) (s,j) (restrict n x) =
      eval (node n s) ((t.expansion.euler j).value (lifted n) x) := by
  rw [grid_expansion, Expr.coord_eq, ← mul_assoc, mul_inv_cancel₀ (count_pos n).ne', one_mul]
  exact congrFun ((t.expansion.euler j).sample_value n x).symm s

/-- Uniform over the entire grid. The same lift has convergent derivatives
of every spatial order by `Expr.jets` applied to the Euler expression. -/
theorem Tree.coord_limit (t : Tree κ) (hx : ∀ j, Jets (fun n => X n j) (x j))
    (j : κ × Bool) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s : Site n,
      |count n * coord (t.grid n) (s,j) (restrict n (X n)) -
        eval (node n s) (gradient t.continuum x j)| < ε := by
  have hu := ((t.expansion.euler j).jets hx).uniform []
  filter_upwards [Metric.tendstoUniformly_iff.mp hu ε hε] with n hn
  intro s
  rw [coord_restrict, (t.represents x j).gradient_eq, abs_sub_comm, ← Real.dist_eq]
  exact hn (node n s)

#print axioms Expr.sample_value
#print axioms Expr.jets
#print axioms Expr.grid_restrict
#print axioms Expr.limit_jets
#print axioms Tree.limit_jets
#print axioms Tree.limit
#print axioms Tree.coord_restrict
#print axioms Tree.coord_limit

end ADM.SplitLimit

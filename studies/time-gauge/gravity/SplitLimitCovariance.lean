import SplitLimit
import SplitLimitSpatial

/-!
Covariance under signed permutations of the coordinates. Transform spatial
profiles, stencil directions and sites together. Canonical labels stay fixed.
-/

noncomputable section
namespace ADM.SplitLimit
open Filter Set TorusSpace
open scoped Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

namespace Spatial

variable (ρ : Spatial) {κ ι : Type} {n : ℕ}

theorem read_neg (k : Offset) : ρ.read (-k) = -ρ.read k := by
  funext i
  cases h : ρ.flip i <;> simp [read, h]

theorem shift_cov (k : Offset) (f : Site n → ℝ) (s : Site n) :
    shift n k (fun u => f (ρ.read u)) s = shift n (ρ.read k) f (ρ.read s) := by
  change f (ρ.read (s + rot n k)) = f (ρ.read s + rot n (ρ.read k))
  rw [read_add, read_rot]

theorem diff_cov (i : Axis) (r : Radius) (f : Site n → ℝ) (s : Site n) :
    gridDiff n (ρ.perm i) r (fun u => f (ρ.read u)) s =
      if ρ.flip i then -(gridDiff n i r f (ρ.read s)) else gridDiff n i r f (ρ.read s) := by
  have hd (j : Axis) (g : Site n → ℝ) (t : Site n) :
      gridDiff n j r g t =
        (2 * r.h n)⁻¹ * (shift n (arm j r n) g t - shift n (-(arm j r n)) g t) := rfl
  simp only [hd, shift_cov, read_neg, read_arm]
  cases ρ.flip i <;> simp only [Bool.false_eq_true, if_true, if_false, neg_neg]
  ring

theorem edge_cov (i : Axis) (b : Bool) (f : Site n → ℝ) (s : Site n) :
    gridEdge n (ρ.perm i) (if ρ.flip i then !b else b) (fun u => f (ρ.read u)) s =
      gridEdge n i b f (ρ.read s) := by
  have he : ρ.read (edgeStep n (ρ.perm i) (if ρ.flip i then !b else b)) = edgeStep n i b := by
    cases h : ρ.flip i <;> cases b <;> simp [edgeStep,read_arm,read_neg,h]
  have hd (j : Axis) (d : Bool) (g : Site n → ℝ) (t : Site n) :
      gridEdge n j d g t = (mesh n)⁻¹ * (shift n (edgeStep n j d) g t - g t) := rfl
  rw [hd,shift_cov,he,hd]

def op : Op → Op
  | .move u => .move (ρ.move u)
  | .diff i r b => .diff (ρ.perm i) r (if ρ.flip i then !b else b)
  | .edge i b d => .edge (ρ.perm i) (if ρ.flip i then !b else b) (if ρ.flip i then !d else d)

theorem act_cov (o : Op) (f : Site n → ℝ) (s : Site n) :
    (gridModel n).act (ρ.op o) (fun u => f (ρ.read u)) s =
      (gridModel n).act o f (ρ.read s) := by
  cases o with
  | move u =>
    change shift n (ρ.write (u.steps n)) (fun v => f (ρ.read v)) s = _
    rw [shift_cov, read_write]
    rfl
  | diff i r b =>
    cases h : ρ.flip i <;> cases b <;>
      simp only [op, gridModel, h, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false,
        if_true, LinearMap.neg_apply, Pi.neg_apply, diff_cov, neg_neg]
  | edge i b d =>
    have he := ρ.edge_cov i b f s
    cases h : ρ.flip i <;> cases b <;> cases d <;>
      simp [op,gridModel,h] at he ⊢ <;> exact he

def expr : Expr ι → Expr ι
  | .coeff f => .coeff (ρ.pull f)
  | .field j => .field j
  | .add p q => .add (expr p) (expr q)
  | .sub p q => .sub (expr p) (expr q)
  | .mul p q => .mul (expr p) (expr q)
  | .step o p => .step (ρ.op o) (expr p)

def tree : Tree κ → Tree κ
  | .leaf e => .leaf (ρ.expr e)
  | .fork l r => .fork (tree l) (tree r)

def config (x : Config n κ) : Config n κ := fun a => x (ρ.read a.1, a.2)

theorem config_restrict (n : ℕ) (x : κ × Bool → R) :
    ρ.config (restrict n x) = restrict n (fun j => ρ.pull (x j)) :=
  funext fun a => (ρ.sample_pull n (x a.2) a.1).symm

theorem value_cov (e : Expr (κ × Bool)) (x : Config n κ) :
    (ρ.expr e).value (gridModel n) (fields (ρ.config x)) =
      fun s => e.value (gridModel n) (fields x) (ρ.read s) := by
  induction e with
  | coeff f => exact funext (ρ.sample_pull n f)
  | field j => rfl
  | add _ _ h k => rw [expr, Expr.value, h, k]; rfl
  | sub _ _ h k => rw [expr, Expr.value, h, k]; rfl
  | mul _ _ h k => rw [expr, Expr.value, h, k]; rfl
  | step o _ h => rw [expr, Expr.value, h]; exact funext (ρ.act_cov o _)

theorem expr_cov (e : Expr (κ × Bool)) (x : Config n κ) :
    (ρ.expr e).grid n (ρ.config x) = e.grid n x := by
  change mean n ((ρ.expr e).value (gridModel n) (fields (ρ.config x))) =
    mean n (e.value (gridModel n) (fields x))
  rw [value_cov, mean_eq, mean_eq]
  exact congrArg ((count n)⁻¹ * ·)
    (Equiv.sum_comp (ρ.sites n) (e.value (gridModel n) (fields x)))

#print axioms read_neg
#print axioms shift_cov
#print axioms diff_cov
#print axioms edge_cov
#print axioms act_cov
#print axioms config_restrict
#print axioms value_cov
#print axioms expr_cov

end Spatial

end ADM.SplitLimit

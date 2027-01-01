import SplitBlockSupport

/-! # A literal polynomial for each periodic lattice stencil -/
noncomputable section
namespace ADM.Split
open SplitLimit SplitWick Finset
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {κ : Type} {n : ℕ}
abbrev Form (κ : Type) := Expr (κ × Bool)
abbrev Chart (n : ℕ) (κ : Type) := Block (Addr n κ)

def degree : Form κ → ℕ
  | .coeff _ => 0
  | .field _ => 1
  | .add p q | .sub p q => max (degree p) (degree q)
  | .mul p q => degree p + degree q
  | .step _ p => degree p

def spread (n : ℕ) (op : Op) (f : Site n → Chart n κ) (x : Site n) : Chart n κ :=
  match op with
  | .move u => f (x + rot n (u.steps n))
  | .diff i r b =>
    let a := arm i r n
    let t := (2*r.h n)⁻¹
    ((f (x + rot n a)).plus ((f (x + rot n (-a))).scale (-1))).scale (if b then -t else t)
  | .edge i b s =>
    let t := (mesh n)⁻¹
    ((f (x + rot n (edgeStep n i b))).plus ((f x).scale (-1))).scale (if b != s then -t else t)

/-- Expand the finite stencil literally, including every coincident letter. -/
def expand (n : ℕ) : Form κ → Site n → Chart n κ
  | .coeff a, x => Block.atom (sample n a x) []
  | .field j, x => Block.atom 1 [(x,j)]
  | .add p q, x => (expand n p x).plus (expand n q x)
  | .sub p q, x => (expand n p x).plus ((expand n q x).scale (-1))
  | .mul p q, x => (expand n p x).prod (expand n q x)
  | .step op p, x => spread n op (expand n p) x

def grid (n : ℕ) (e : Form κ) : Chart n κ :=
  (Block.collect univ (expand n e)).scale (count n)⁻¹

theorem eval_spread (x : Config n κ) (o : Op) (f : Site n → Chart n κ) (s : Site n) :
    (spread n o f s).eval x = (gridModel n).act o (fun u => (f u).eval x) s := by
  cases o with
  | move => rfl
  | diff i r b =>
    cases b <;> simp only [spread,Block.eval_scale,Block.eval_plus] <;>
      simp [gridModel,gridDiff,shift] <;> ring_nf <;> simp
  | edge i b d =>
    cases b <;> cases d <;> simp [spread,gridModel,gridEdge,shift] <;> ring_nf <;> simp

theorem eval_expand (x : Config n κ) (e : Form κ) (s : Site n) :
    (expand n e s).eval x = e.value (gridModel n) (fields x) s := by
  induction e generalizing s with
  | coeff a =>
    rw [expand,Block.eval_atom,Expr.value]
    change sample n a s * 1 = _
    rw [mul_one]
    rfl
  | field j => simp [expand,mono,Expr.value,fields]
  | add p q hp hq => simp only [expand,Block.eval_plus,hp,hq,Expr.value,Pi.add_apply]
  | sub p q hp hq => simp [expand,hp,hq,Expr.value,sub_eq_add_neg]
  | mul p q hp hq => simp only [expand,Block.eval_prod,hp,hq,Expr.value,Pi.mul_apply]
  | step o p hp => simp only [expand,eval_spread,hp,Expr.value]

theorem eval_grid (n : ℕ) (e : Form κ) : (grid n e).eval = e.grid n := by
  funext x
  rw [grid,Block.eval_scale,Block.eval_collect]
  simp only [eval_expand]
  rfl

theorem degree_expand (n : ℕ) (e : Form κ) (s : Site n) :
    (expand n e s).Degree (degree e) := by
  induction e generalizing s with
  | coeff => exact Block.deg_atom _ le_rfl
  | field => exact Block.deg_atom _ le_rfl
  | add p q hp hq => exact (hp s).plus (hq s)
  | sub p q hp hq => exact (hp s).plus ((hq s).scale _)
  | mul p q hp hq => exact (hp s).prod (hq s)
  | step o p hp =>
    cases o with
    | move => exact hp _
    | diff | edge =>
      rw [expand,degree,spread,← max_self (degree p)]
      exact ((hp _).plus ((hp _).scale _)).scale _

theorem degree_grid (n : ℕ) (e : Form κ) : (grid n e).Degree (degree e) :=
  (Block.deg_collect _ (fun s _ => degree_expand n e s)).scale _

#print axioms eval_spread
#print axioms eval_expand
#print axioms eval_grid
#print axioms degree_expand
#print axioms degree_grid

end ADM.Split

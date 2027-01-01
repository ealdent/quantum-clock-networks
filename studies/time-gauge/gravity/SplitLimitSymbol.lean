import SplitLimitVariation

/-! Symbolic closure under arbitrary fixed finite Poisson bracket trees. -/

noncomputable section
namespace ADM.SplitLimit
open Filter Set TorusSpace
open scoped Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

variable {A ι κ : Type} [CommRing A] [Algebra ℝ A] [Fintype κ]

namespace Expr

def total (e : κ → Expr ι) : Expr ι :=
  (Finset.univ : Finset κ).toList.foldr (fun a p => .add (e a) p) (.coeff 0)

theorem value_total (M : Model A) (x : ι → A) (e : κ → Expr ι) :
    (total e).value M x = ∑ a, (e a).value M x := by
  have h (l : List κ) :
      value M x (l.foldr (fun a p => .add (e a) p) (.coeff 0)) =
        (l.map fun a => (e a).value M x).sum := by
    induction l with
    | nil => simp [value]
    | cons _ _ ih => simp only [List.foldr_cons, value, ih, List.map_cons, List.sum_cons]
  rw [total, h, Finset.sum_map_toList]

variable [DecidableEq κ]

def bracket (e f : Expr (κ × Bool)) : Expr (κ × Bool) :=
  total fun a : κ =>
    .sub (.mul (e.euler (a,false)) (f.euler (a,true)))
      (.mul (e.euler (a,true)) (f.euler (a,false)))

theorem value_bracket (M : Model A) (x : κ × Bool → A) (e f : Expr (κ × Bool)) :
    (e.bracket f).value M x = ∑ a : κ,
      ((e.euler (a,false)).value M x * (f.euler (a,true)).value M x -
       (e.euler (a,true)).value M x * (f.euler (a,false)).value M x) := by
  rw [bracket, value_total]
  rfl

end Expr

/-- A fixed finite expression, independent of grid size. -/
def Tree.expansion [DecidableEq κ] : Tree κ → Expr (κ × Bool)
  | .leaf e => e
  | .fork l r => l.expansion.bracket r.expansion

#print axioms Expr.value_total
#print axioms Expr.value_bracket

end ADM.SplitLimit

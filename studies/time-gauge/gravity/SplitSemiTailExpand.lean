import SplitSemiTailSpan

/-! # Level and coefficient mass of each fixed tree and product -/
noncomputable section
namespace ADM.Split.Semi
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
open SplitADM (Slot)
open Repeat (End Fock)
open Moment (CellPoly)
variable {n : ℕ}

theorem Span.sum {d : ℝ} {x : Config n Slot} {k : ℕ} {ι : Type} (S : Finset ι)
    {p : ι → Config n Slot → ℝ} {X : ι → End} {A : ι → ℝ}
    (h : ∀ i ∈ S, Span d x k (p i) (X i) (A i)) :
    Span d x k (fun z => ∑ i ∈ S, p i z) (∑ i ∈ S, X i) (∑ i ∈ S, A i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem Span.wick {k : ℕ} (P : Chart n Slot) (hp : P.Degree k) (d : ℝ) (x : Config n Slot) :
    Span d x k P.eval (P.wick (displaced (Fock n) x d)) (Cost.mass P) := by
  refine Span.sum P.terms (p:=fun i z => P.c i * mono z (P.w i))
    (X:=fun i => (P.c i:ℂ) • (displaced (Fock n) x d).W (P.w i))
    (A:=fun i => |P.c i|) ?_
  intro i hi
  have h := (Span.single (x:=x) (d:=d) (k:=k) (.word (P.w i)) (hp i hi)).smul (P.c i)
  rw [mul_one] at h
  exact h

/-- A level independent of the number of lattice sites. -/
def treeLevel : SplitLimit.Tree Slot → ℕ
  | .leaf e => degree e
  | .fork u v => max (treeLevel u) (treeLevel v) + 1

/-- Mass of the outer expansion. The divided bracket stays inside each test. -/
def treeCost (n : ℕ) : SplitLimit.Tree Slot → ℝ
  | .leaf e => Cost.mass (grid n e)
  | .fork u v => treeCost n u * treeCost n v

def productLevel : List (SplitLimit.Tree Slot) → ℕ
  | [] => 0
  | t::w => max (treeLevel t) (productLevel w) + 1

def productCost (n : ℕ) (w : List (SplitLimit.Tree Slot)) : ℝ :=
  (w.map (treeCost n)).prod

theorem tree_span (t : SplitLimit.Tree Slot) (d : ℝ) (x : Config n Slot) :
    Span d x (treeLevel t) (t.grid n)
      (tree (fun _ : Unit => d^2) (fun _ => displaced (Fock n) x d) t ())
      (treeCost n t) := by
  induction t with
  | leaf e =>
    rw [SplitLimit.Tree.grid,←eval_grid]
    exact Span.wick _ (degree_grid _ _) d x
  | fork u v hu hv => exact hu.pair hv

theorem product_span (w : List (SplitLimit.Tree Slot)) (d : ℝ) (x : Config n Slot) :
    Span d x (productLevel w) (predicted w) (raw w d x) (productCost n w) := by
  induction w with
  | nil => exact Span.single (.word []) le_rfl
  | cons t w ih => exact (tree_span t d x).mul ih

theorem product_estimate (w : List (SplitLimit.Tree Slot)) (d : ℝ) (x : Config n Slot)
    (v : CellPoly) (ε : ℝ) (h : ∀ t : Test n, t.level ≤ productLevel w → t.error d x v < ε) :
    ‖Finite.embed (raw w d x v) - (predicted w x:ℂ) • Finite.embed v‖ ≤ productCost n w * ε :=
  (product_span w d x).estimate v ε h

#print axioms Span.sum
#print axioms Span.wick
#print axioms treeLevel
#print axioms treeCost
#print axioms productLevel
#print axioms productCost
#print axioms tree_span
#print axioms product_span
#print axioms product_estimate
end ADM.Split.Semi

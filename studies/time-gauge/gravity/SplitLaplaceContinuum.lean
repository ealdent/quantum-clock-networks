import SplitLaplaceBase

/-! # The new normal has exactly the same erased expression and continuum functionals -/
noncomputable section
namespace ADM.Split.Laplace
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat FlatPair Dispersion
variable {n : ℕ}

theorem erase_total {ι κ : Type} [Fintype κ] (e : κ → Expr ι) :
    (Expr.total e).erase = Expr.total (fun i => (e i).erase) := by
  unfold Expr.total
  induction (univ : Finset κ).toList with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr_cons,Expr.erase,ih]

theorem erase_second (a b i j : I) :
    (secondEdge a b i j).erase = (ddq a b i j).erase := by
  by_cases h : a = b
  · subst b
    rw [edge_same]
    rfl
  · rw [edge_mixed h]

private theorem erase_gamma (a k i j : I) :
    (gammaWith secondEdge a k i j).erase = (gammaDE a k i j).erase := by
  simp only [gammaWith,gammaDE,erase_total,Expr.erase,firstWith,firstDE,erase_second]

private theorem erase_ricci (i j : I) :
    (ricciWith secondEdge i j).erase = (ricciE i j).erase := by
  simp only [ricciWith,ricciE,erase_total,Expr.erase,erase_gamma]

theorem erase_normal (f : R) : (normalEdge f).erase = (normal f).erase := by
  simp only [normalEdge,normal,potentialWith,potential,pairE,erase_total,Expr.erase,erase_ricci]

theorem continuum (f : R) : (CE f).continuum = (C f).continuum := by
  rw [←Tree.continuum_erase (CE f),←Tree.continuum_erase (C f),CE,C,Tree.erase,
    Tree.erase,erase_normal]

theorem continuum_CC (f g : R) :
    (SplitLimit.Tree.fork (CE f) (CE g)).continuum = (B f g).continuum :=
  (Tree.fork_congr (continuum f) (continuum g)).trans (CC f g)

theorem continuum_DC (X : Vec R) (f : R) :
    (SplitLimit.Tree.fork (D X) (CE f)).continuum =
      (CE (lapseRate X f)).continuum :=
  ((Tree.fork_congr (s:=D X) rfl (continuum f)).trans (DC X f)).trans
    (continuum _).symm

#print axioms erase_total
#print axioms erase_second
#print axioms erase_normal
#print axioms continuum
#print axioms continuum_CC
#print axioms continuum_DC

end ADM.Split.Laplace

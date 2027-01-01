import SplitEvenWickContact

/-! The displaced divided commutator with either normal stencil. -/
noncomputable section
namespace ADM.Split.EvenWick
open SplitLimit SplitWick TorusSpace Finset SplitADM Repeat
open EvenNode (blend DB)
open NodalWick (SafeAt covariance raw_fork)
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

variable {n : ℕ} {d : ℝ}

theorem safe_shift_normal (x : Raw n) (d : ℝ) (hn : 20 ≤ n) {k u : E}
    (hu : Normal n k u) (r : ℝ) (X : Vec R) (f : R) :
    SafeAt (Semi.displaced (Fock n) x d) (.fork (DB r X) (.leaf (lapse k u f))) :=
  ⟨trivial, trivial, EvenNode.exact_normal (covariance x d) hn hu r X f⟩

theorem shift_normal (x : Raw n) (hd : d ≠ 0) (hn : 20 ≤ n) {k u : E}
    (hu : Normal n k u) (r : ℝ) (X : Vec R) (f : R) :
    Grid.gram 1 (Semi.raw [.fork (DB r X) (.leaf (lapse k u f))] d x 1) =
      (poisson ((blend r X).grid n) ((lapse k u f).grid n) x : ℂ) :=
  (safe_shift_normal x d hn hu r X f).expectation x hd

theorem dc (x : Raw n) (hd : d ≠ 0) (hn : 20 ≤ n) (r : ℝ) (X : Vec R) (f : R) :
    Grid.gram 1 (Semi.raw [.fork (DB r X) (Laplace.CE f)] d x 1) =
      (poisson ((blend r X).grid n) ((Laplace.normalEdge f).grid n) x : ℂ) :=
  shift_normal x hd hn (Laplace.fit_edge hn) r X f

theorem dc_centered (x : Raw n) (hd : d ≠ 0) (hn : 20 ≤ n) (r : ℝ) (X : Vec R) (f : R) :
    Grid.gram 1 (Semi.raw [.fork (DB r X) (C f)] d x 1) =
      (poisson ((blend r X).grid n) ((normal f).grid n) x : ℂ) :=
  shift_normal x hd hn (fit_normal hn) r X f

theorem dc_commutator (x : Raw n) (hd : d ≠ 0) (hn : 20 ≤ n) (r : ℝ)
    (X : Vec R) (f : R) :
    Grid.gram 1 (Semi.Test.D d (Semi.raw [DB r X] d x) (Semi.raw [Laplace.CE f] d x) 1) =
      (poisson ((blend r X).grid n) ((Laplace.normalEdge f).grid n) x : ℂ) := by
  rw [← raw_fork, dc x hd hn]

theorem dc_centered_commutator (x : Raw n) (hd : d ≠ 0) (hn : 20 ≤ n) (r : ℝ)
    (X : Vec R) (f : R) :
    Grid.gram 1 (Semi.Test.D d (Semi.raw [DB r X] d x) (Semi.raw [C f] d x) 1) =
      (poisson ((blend r X).grid n) ((normal f).grid n) x : ℂ) := by
  rw [← raw_fork, dc_centered x hd hn]

#print axioms safe_shift_normal
#print axioms shift_normal
#print axioms dc
#print axioms dc_centered
#print axioms dc_commutator
#print axioms dc_centered_commutator

end ADM.Split.EvenWick

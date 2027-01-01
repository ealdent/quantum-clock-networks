import SplitNodalWickTree
import SplitNodeShiftFit

/-! Exact vacuum tests of the nodal ADM commutators at finite cutoff. -/
noncomputable section
namespace ADM.Split.NodalWick
open SplitLimit SplitWick TorusSpace Finset SplitADM Repeat
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ} {d : ℝ}

open NodeShift (spatial DS fit_spatial)

theorem safe_shift_pair (x : Raw n) (d : ℝ) {e g : E} (he : Shift n e) (hg : Shift n g) :
    SafeAt (Semi.displaced (Fock n) x d) (.fork (.leaf e) (.leaf g)) :=
  ⟨trivial, trivial, Shift.dd (covariance x d) he hg⟩

theorem shift_pair (x : Raw n) (hd : d ≠ 0) {e g : E} (he : Shift n e) (hg : Shift n g) :
    Grid.gram 1 (Semi.raw [.fork (.leaf e) (.leaf g)] d x 1) =
      (poisson (e.grid n) (g.grid n) x : ℂ) :=
  (safe_shift_pair x d he hg).expectation x hd

theorem spatial_leaf (x : Raw n) (d : ℝ) (X : Vec R) :
    Grid.gram 1 (Semi.raw [DS X] d x 1) = ((spatial X).grid n x : ℂ) :=
  leaf x d (spatial X)

/-- The two actual nodal spatial shifts, with arbitrary displacement and finite scale. -/
theorem dd (x : Raw n) (hd : d ≠ 0) (X Y : Vec R) :
    Grid.gram 1 (Semi.raw [.fork (DS X) (DS Y)] d x 1) =
      (poisson ((spatial X).grid n) ((spatial Y).grid n) x : ℂ) :=
  shift_pair x hd (fit_spatial n X) (fit_spatial n Y)

theorem dd_commutator (x : Raw n) (hd : d ≠ 0) (X Y : Vec R) :
    Grid.gram 1 (Semi.Test.D d (Semi.raw [DS X] d x) (Semi.raw [DS Y] d x) 1) =
      (poisson ((spatial X).grid n) ((spatial Y).grid n) x : ℂ) := by
  rw [← raw_fork, dd x hd]

/-- Any fixed list of further linear commutators retains the exact finite symbol. -/
theorem dd_probes (x : Raw n) (hd : d ≠ 0) (X Y : Vec R) (es : List E)
    (he : ∀ e ∈ es, degree e ≤ 1) :
    Grid.gram 1 (Semi.raw [W.probe (.fork (DS X) (DS Y)) es] d x 1) =
      ((W.probe (.fork (DS X) (DS Y)) es).grid n x : ℂ) :=
  ((safe_shift_pair x d (fit_spatial n X) (fit_spatial n Y)).probes es he).expectation x hd

theorem safe_shift_normal (x : Raw n) (d : ℝ) (hn : 20 ≤ n)
    {e k u : E} (he : Shift n e) (hu : Normal n k u) (f : R) :
    SafeAt (Semi.displaced (Fock n) x d) (.fork (.leaf e) (.leaf (lapse k u f))) :=
  ⟨trivial, trivial, Shift.dh (covariance x d) he hn hu f⟩

theorem safe_normal_pair (x : Raw n) (d : ℝ) {k u : E}
    (hu : Normal n k u) (f g : R) :
    SafeAt (Semi.displaced (Fock n) x d)
      (.fork (.leaf (lapse k u f)) (.leaf (lapse k u g))) :=
  ⟨trivial, trivial, Normal.hh (covariance x d) hu f g⟩

theorem shift_normal (x : Raw n) (hd : d ≠ 0) (hn : 20 ≤ n)
    {e k u : E} (he : Shift n e) (hu : Normal n k u) (f : R) :
    Grid.gram 1 (Semi.raw [.fork (.leaf e) (.leaf (lapse k u f))] d x 1) =
      (poisson (e.grid n) ((lapse k u f).grid n) x : ℂ) :=
  (safe_shift_normal x d hn he hu f).expectation x hd

theorem normal_pair (x : Raw n) (hd : d ≠ 0) {k u : E}
    (hu : Normal n k u) (f g : R) :
    Grid.gram 1 (Semi.raw [.fork (.leaf (lapse k u f)) (.leaf (lapse k u g))] d x 1) =
      (poisson ((lapse k u f).grid n) ((lapse k u g).grid n) x : ℂ) :=
  (safe_normal_pair x d hu f g).expectation x hd

theorem dc (x : Raw n) (hd : d ≠ 0) (hn : 20 ≤ n) (X : Vec R) (f : R) :
    Grid.gram 1 (Semi.raw [.fork (DS X) (Laplace.CE f)] d x 1) =
      (poisson ((spatial X).grid n) ((Laplace.normalEdge f).grid n) x : ℂ) :=
  shift_normal x hd hn (fit_spatial n X) (Laplace.fit_edge hn) f

theorem dc_centered (x : Raw n) (hd : d ≠ 0) (hn : 20 ≤ n) (X : Vec R) (f : R) :
    Grid.gram 1 (Semi.raw [.fork (DS X) (C f)] d x 1) =
      (poisson ((spatial X).grid n) ((normal f).grid n) x : ℂ) :=
  shift_normal x hd hn (fit_spatial n X) (fit_normal hn) f

theorem cc (x : Raw n) (hd : d ≠ 0) (hn : 20 ≤ n) (f g : R) :
    Grid.gram 1 (Semi.raw [.fork (Laplace.CE f) (Laplace.CE g)] d x 1) =
      (poisson ((Laplace.normalEdge f).grid n) ((Laplace.normalEdge g).grid n) x : ℂ) :=
  normal_pair x hd (Laplace.fit_edge hn) f g

theorem cc_centered (x : Raw n) (hd : d ≠ 0) (hn : 20 ≤ n) (f g : R) :
    Grid.gram 1 (Semi.raw [.fork (C f) (C g)] d x 1) =
      (poisson ((normal f).grid n) ((normal g).grid n) x : ℂ) :=
  normal_pair x hd (fit_normal hn) f g

#print axioms safe_shift_pair
#print axioms safe_shift_normal
#print axioms safe_normal_pair
#print axioms dd_probes
#print axioms shift_pair
#print axioms spatial_leaf
#print axioms dd
#print axioms dd_commutator
#print axioms shift_normal
#print axioms normal_pair
#print axioms dc
#print axioms dc_centered
#print axioms cc
#print axioms cc_centered

end ADM.Split.NodalWick

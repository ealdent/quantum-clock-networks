import SplitADMKinetic

/-! # The cofactor expansion of curvature has separated derivative factors -/
noncomputable section
namespace ADM.Split
open SplitLimit SplitWick Finset
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM TorusSpace
variable {n : ℕ} (x : Site n)

theorem ring_self (r : ℕ) : RingAt r x x := by
  refine ⟨0,?_,fun _ => Or.inr (Or.inl rfl)⟩
  ext i
  simp [rot]

theorem fit_first (r : Radius) (l i j : I) : Fits x (Layer (r.steps n) x) (firstE r l i j) :=
  (((fit_dq x r i l j).add (fit_dq x r j l i)).sub (fit_dq x r l i j)).coeff_left _

theorem fit_firstD (a l i j : I) : Fits x (Potential x) (firstDE a l i j) :=
  (((fit_ddq x a i l j).add (fit_ddq x a j l i)).sub (fit_ddq x a l i j)).coeff_left _

theorem fit_gamma (r : Radius) (k i j : I) : Fits x (Layer (r.steps n) x) (gammaE r k i j) :=
  Fits.total fun l => (fit_cof x k l).left (fit_first x r l i j) (ring_self x _)

variable (hn : 20 ≤ n)
include hn

theorem fit_gammaD (a k i j : I) : Fits x (Potential x) (gammaDE a k i j) :=
  Fits.total fun l => (fit_cof x k l).left
    (((fit_delta x).left (fit_firstD x a l i j) (close_self x)).sub
      (Fits.total fun u => (fit_dq x r1 a l u).layers (fit_gamma x r2 u i j) hn))
    (close_self x)

theorem fit_ricci (i j : I) : Fits x (Potential x) (ricciE i j) := by
  have tr (k : I) : Fits x (Layer 1 x) (Expr.total fun l => gammaE r1 l k l) :=
    Fits.total fun l => fit_gamma x r1 l k l
  exact Fits.total fun k =>
    (((fit_gammaD x hn k k i j).add ((tr k).layers (fit_gamma x r2 k i j) hn)).sub
      (Fits.total fun l => (fit_gamma x r1 k i l).layers
         (fit_gamma x r2 l k j) hn)).sub (fit_gammaD x hn i k j k)

theorem fit_potential : Fits x (Potential x) potential :=
  (Fits.zero _ _).sub (Fits.total fun i => Fits.total fun j =>
    (fit_cof x i j).left (fit_ricci x hn i j) (close_self x))

theorem fit_normal : Normal n kinetic potential :=
  ⟨fun x => fit_kinetic x,fun x => fit_potential x hn⟩

#print axioms ring_self
#print axioms fit_first
#print axioms fit_firstD
#print axioms fit_gamma
#print axioms fit_gammaD
#print axioms fit_ricci
#print axioms fit_potential
#print axioms fit_normal

end ADM.Split

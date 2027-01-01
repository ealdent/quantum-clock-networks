import SplitAllKernelFlow
import SplitAllKernelFit

/-! Exact finite vacuum commutators for arbitrary displacement kernels. -/
noncomputable section
namespace ADM.Split.AllKernel
open SplitLimit TorusSpace Finset SplitADM
open Repeat (Raw Cell)
open EvenNode (directed)
open ShiftFlow (strain vary metricDir withMetric)
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

variable {ι κ : Type} {n : ℕ}

open SplitWick
open NodalWick (SafeAt covariance raw_fork)
variable {d : ℝ}

theorem safe_dd (x : Raw n) (d : ℝ)
    (S : Finset ι) (w : ι → ℝ) (o : ι → Near)
    (T : Finset κ) (b : κ → ℝ) (q : κ → Near) (X Y : Vec R) :
    SafeAt (Semi.displaced (Repeat.Fock n) x d) (.fork (DK S w o X) (DK T b q Y)) :=
  ⟨trivial, trivial, EvenWick.exact_mixed (covariance x d)
    (mixed_kernel n S w o X) (mixed_kernel n T b q Y)⟩

theorem dd (x : Raw n) (hd : d ≠ 0)
    (S : Finset ι) (w : ι → ℝ) (o : ι → Near)
    (T : Finset κ) (b : κ → ℝ) (q : κ → Near) (X Y : Vec R) :
    Grid.gram 1 (Semi.raw [.fork (DK S w o X) (DK T b q Y)] d x 1) =
      (poisson ((kernel S w o X).grid n) ((kernel T b q Y).grid n) x : ℂ) :=
  (safe_dd x d S w o T b q X Y).expectation x hd

/-- This identity allows all displacements, including the origin. Neither
collection of coefficients needs to be normalized for the Wick equality. -/
theorem dd_commutator (x : Raw n) (hd : d ≠ 0)
    (S : Finset ι) (w : ι → ℝ) (o : ι → Near)
    (T : Finset κ) (b : κ → ℝ) (q : κ → Near) (X Y : Vec R) :
    Grid.gram 1 (Semi.Test.D d (Semi.raw [DK S w o X] d x)
      (Semi.raw [DK T b q Y] d x) 1) =
      (poisson ((kernel S w o X).grid n) ((kernel T b q Y).grid n) x : ℂ) := by
  rw [← raw_fork, dd x hd]

variable {S : Finset ι} {T : Finset κ} {w : ι → ℝ} {b : κ → ℝ} {z : Raw n}

theorem flat_commutator (hz : AxialData.Flat z) (hd : d ≠ 0)
    (hw : Normalized S w) (hb : Normalized T b) (o : ι → Near) (q : κ → Near)
    (X Y : Vec R) :
    Grid.gram 1 (Semi.Test.D d (Semi.raw [DK S w o X] d z)
      (Semi.raw [DK T b q Y] d z) 1) =
      (((kernel S w o X).grid n (vary z Y) - (kernel T b q Y).grid n (vary z X) : ℝ) : ℂ) := by
  rw [dd_commutator z hd, bracket hz hw hb]

variable {o : ι → Near}

/-- With a placement certificate the same kernel is also valid against
any normal which satisfies the finite support hypotheses. -/
theorem safe_normal (x : Raw n) (d : ℝ) (h : Placement n S w o)
    {k u : E} (hn : Normal n k u) (X : Vec R) (f : R) :
    SafeAt (Semi.displaced (Repeat.Fock n) x d)
      (.fork (DK S w o X) (.leaf (lapse k u f))) :=
  EvenWick.safe_clear_normal x d (clear_kernel h X) hn f

theorem normal_commutator (x : Raw n) (hd : d ≠ 0) (h : Placement n S w o)
    {k u : E} (hn : Normal n k u) (X : Vec R) (f : R) :
    Grid.gram 1 (Semi.Test.D d (Semi.raw [DK S w o X] d x)
      (Semi.raw [.leaf (lapse k u f)] d x) 1) =
      (poisson ((kernel S w o X).grid n) ((lapse k u f).grid n) x : ℂ) := by
  rw [← raw_fork]
  exact (safe_normal x d h hn X f).expectation x hd

#print axioms safe_dd
#print axioms dd
#print axioms dd_commutator
#print axioms flat_commutator
#print axioms safe_normal
#print axioms normal_commutator

end ADM.Split.AllKernel

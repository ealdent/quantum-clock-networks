import TorusMotionIdentityBase
import TorusMotionNorm

/-! # Curvature on a wave fibre

The comparison uses two metrics with the same spatial gradient. Pointwise
bounds include the diagonal case and do not divide by the distance. -/
noncomputable section
namespace ADM.Quantum.Motion
open TorusSpace Finset Filter
open scoped Topology
open TorusAtlas (Atlas Ball)
open TorusLapse (Cap cap_mul cap_sum)
open TorusStaticCurv (ConnCap gradSq grad_bound linear_cap)
open EinsteinVertex (gradient raised)
open LatticeReduced (connectionLinear)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

/-- Scalar curvature times the volume density for the normalized metric. -/
def rho (z : Q) := (g z).v * (g z).ric

namespace Curvature
variable {x : Point} {z w : Q} {X : Tensor R} {t m n : ℝ}

theorem rho_pair (z : Q) : rho z = pair (g z).dens (ricci chart (g z).G) := by
  rw [rho, Metric.dens, pair_comm, pair_mul, pair_comm _ (g z).b, Metric.ric]

/-- The only integration by parts used in the weak curvature estimate. -/
theorem smeared (z : Q) (f : R) : avg (f * rho z) =
    avg (f * EinsteinVertex.contract (g z).dens (g z).G (g z).G) -
      avg (dot (grad chart f) ((g z).current (g z).G)) := by
  have hs : Sym (g z).dens := fun i j => by
    simp only [Metric.dens, Pi.smul_apply, (g z).sb i j]
  have h := (g z).palatini_smeared integral f (g z).G
  change avg _ = -avg _ at h
  rw [rho_pair, EinsteinVertex.contract_subtract hs _ (g z).torsion,
    mul_add, map_add, h, add_comm, sub_eq_add_neg]

/-- Both metric entries, and their difference at the relative scale `t`. -/
structure Control (x : Point) (t : ℝ) (a b : R) (m : ℝ) : Prop where
  left : |eval x a| ≤ m
  right : |eval x b| ≤ m
  diff : |eval x (a - b)| ≤ t * m

namespace Control
variable {a b c d : R}

theorem same (ht : 0 ≤ t) (h : |eval x a| ≤ m) : Control x t a a m := by
  refine ⟨h, h, ?_⟩
  rw [sub_self, map_zero, abs_zero]
  exact mul_nonneg ht ((abs_nonneg _).trans h)

theorem add (h : Control x t a b m) (k : Control x t c d n) :
    Control x t (a + c) (b + d) (m + n) := by
  constructor
  · rw [map_add]
    exact (abs_add_le _ _).trans (add_le_add h.left k.left)
  · rw [map_add]
    exact (abs_add_le _ _).trans (add_le_add h.right k.right)
  · rw [show a + c - (b + d) = (a - b) + (c - d) by abel, map_add, mul_add]
    exact (abs_add_le _ _).trans (add_le_add h.diff k.diff)

theorem neg (h : Control x t a b m) : Control x t (-a) (-b) m := by
  constructor
  · rw [map_neg, abs_neg]
    exact h.left
  · rw [map_neg, abs_neg]
    exact h.right
  · rw [show -a - -b = -(a - b) by abel, map_neg, abs_neg]
    exact h.diff

theorem sub (h : Control x t a b m) (k : Control x t c d n) :
    Control x t (a - c) (b - d) (m + n) := by
  rw [sub_eq_add_neg, sub_eq_add_neg b]
  exact h.add k.neg

theorem mul (h : Control x t a b m) (k : Control x t c d n) :
    Control x t (a * c) (b * d) (2 * (m * n)) := by
  have hm := (abs_nonneg _).trans h.left
  have hn := (abs_nonneg _).trans k.left
  have hmn : m * n ≤ 2 * (m * n) := by
    rw [two_mul]
    exact le_add_of_nonneg_right (mul_nonneg hm hn)
  constructor
  · rw [map_mul]
    exact (cap_mul h.left k.left).trans hmn
  · rw [map_mul]
    exact (cap_mul h.right k.right).trans hmn
  · rw [show a*c - b*d = (a-b)*c + b*(c-d) by ring, map_add, map_mul, map_mul]
    refine (abs_add_le _ _).trans ((add_le_add (cap_mul h.diff k.left)
      (cap_mul h.right k.diff)).trans (le_of_eq ?_))
    ring

theorem sum {a b : I → R} (h : ∀ i, Control x t (a i) (b i) m) :
    Control x t (∑ i, a i) (∑ i, b i) (3 * m) := by
  constructor
  · rw [map_sum]
    exact cap_sum fun i => (h i).left
  · rw [map_sum]
    exact cap_sum fun i => (h i).right
  · rw [← sum_sub_distrib, map_sum, mul_left_comm t]
    exact cap_sum fun i => (h i).diff

#print axioms same
#print axioms add
#print axioms neg
#print axioms sub
#print axioms mul
#print axioms sum
end Control

/-- The first derivatives agree as fields. Hence the second derivatives
also agree. The size hypotheses control one factor of each quadratic term. -/
structure Comparison (z w : Q) (X : Tensor R) (t : ℝ) : Prop where
  nonneg : 0 ≤ t
  first : gradient (g z).q = gradient X
  second : gradient (g w).q = gradient X
  small : ∀ x, ConnCap x (gradient X) 1
  inv : ∀ x i j, Control x t ((g z).b i j) ((g w).b i j) 2
  dens : ∀ x i j, Control x t ((g z).dens i j) ((g w).dens i j) 2

def Close (z : Q) := ∀ x, Cap x ((g z).q - delta) (1 / 256000)

theorem Close.inv (hq : Close z) (x : Point) : Cap x (g z).b 2 := by
  have hb := (TorusStaticCurv.inverse_bound (hq x) (by norm_num)).plus (Cap.delta x)
  rw [sub_add_cancel] at hb
  exact hb.le (by norm_num)

theorem Close.dens (hq : Close z) (x : Point) : Cap x (g z).dens 2 := by
  have hd := (TorusStaticCurv.density_bound (hq x) (by norm_num)).plus (Cap.delta x)
  rw [sub_add_cancel] at hd
  exact hd.le (by norm_num)

theorem diagonal (hq : Close z) (he : gradient (g z).q = gradient X)
    (hs : ∀ x, ConnCap x (gradient X) 1) : Comparison z z X 0 :=
  ⟨le_rfl, he, he, hs, fun x i j => Control.same le_rfl (hq.inv x i j),
    fun x i j => Control.same le_rfl (hq.dens x i j)⟩

#print axioms rho_pair
#print axioms smeared
#print axioms Close.inv
#print axioms Close.dens
#print axioms diagonal
end Curvature
end ADM.Quantum.Motion

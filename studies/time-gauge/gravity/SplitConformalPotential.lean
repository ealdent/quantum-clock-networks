import SplitConformalAlgebra

/-! # Degree six in the central metric for mixed pulse responses -/
noncomputable section
namespace ADM.Split.FlatPair.Conformal
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open Cost (Nearby)
open scoped BigOperators Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}


/-- Only the symmetric metric at s is compared. -/
def MetricScale (s : Cell n) (x y : Raw n) (t : ℝ) : Prop :=
  ∀ i j, read x s (q i j) = t * read y s (q i j)

theorem kinetic_fixed (s : Cell n) : Fixed s kinetic := by
  intro x u hu
  have h (b : Bool) (i j : I) : read (x+u) s (symField id b i j) =
      read x s (symField id b i j) := by
    simp only [symField, read_mul, read_add, read_half, id_eq, read_letter, Pi.add_apply, hu _,
      add_zero]
  simp only [kinetic, pairE, loweredE, deltaE, read_mul, minus, read_add, read_total, read_half,
    q, p, h]

private theorem deriv (n : ℕ) (r : Radius) (a i j : I) : AdditiveRead n (dq r a i j) :=
  (((AdditiveRead.letter n _).diff a r).add ((AdditiveRead.letter n _).diff a r)).half

private theorem secondDeriv (n : ℕ) (a b i j : I) : AdditiveRead n (ddq a b i j) :=
  ((((AdditiveRead.letter n _).diff b r1).diff a r1).add
    (((AdditiveRead.letter n _).diff b r1).diff a r1)).half

private theorem first (n : ℕ) (r : Radius) (l i j : I) : AdditiveRead n (firstE r l i j) :=
  (((deriv n r _ _ _).add (deriv n r _ _ _)).sub (deriv n r _ _ _)).half

private theorem firstD (n : ℕ) (a l i j : I) : AdditiveRead n (firstDE a l i j) :=
  (((secondDeriv n _ _ _ _).add (secondDeriv n _ _ _ _)).sub (secondDeriv n _ _ _ _)).half

variable {s : Cell n} {x y : Raw n} {t : ℝ}

namespace MetricScale

private theorem pos (h : MetricScale s x y t) (i j : I) : Ground s x y t 1 (q i j) := by
  constructor
  · intro z u hu
    simp only [q, symField, read_mul, read_add, read_half, id_eq, read_letter, Pi.add_apply, hu _,
      add_zero]
  rw [h, pow_one]

private theorem minor (h : MetricScale s x y t) (a b c d : I) :
    Ground s x y t 2 (.sub (.mul (q a b) (q c d)) (.mul (q a d) (q c b))) :=
  ((h.pos _ _).mul (h.pos _ _)).sub ((h.pos _ _).mul (h.pos _ _))

private theorem cofactor (h : MetricScale s x y t) (i j : I) :
    Ground s x y t 2 (cofE i j) := by
  fin_cases i <;> fin_cases j <;>
    exact ((h.pos _ _).mul (h.pos _ _)).sub ((h.pos _ _).mul (h.pos _ _))

private theorem determinant (h : MetricScale s x y t) : Ground s x y t 3 deltaE :=
  ((h.pos _ _).mul (h.minor _ _ _ _)).sub ((h.pos _ _).mul (h.minor _ _ _ _)) |>.add
    ((h.pos _ _).mul (h.minor _ _ _ _))

private theorem connection (h : MetricScale s x y t) (r : Radius) (k i j : I) :
    Slope s x y t 2 (gammaE r k i j) :=
  Slope.total fun _ => (h.cofactor _ _).slope ((first n r _ _ _).slope s x y t)

private theorem connectionD (h : MetricScale s x y t) (a k i j : I) :
    Weight s x y t 4 (gammaDE a k i j) :=
  Weight.total fun _ => (h.cofactor _ _).weight
    (((h.determinant.slope ((firstD n _ _ _ _).slope s x y t)).weight 2).sub
      (Weight.total fun _ => ((deriv n r1 _ _ _).slope s x y t).mul (h.connection r2 _ _ _)))

private theorem ric (h : MetricScale s x y t) (i j : I) : Weight s x y t 4 (ricciE i j) :=
  Weight.total fun _ =>
    (((h.connectionD _ _ _ _).add
      ((Slope.total fun _ => h.connection r1 _ _ _).mul (h.connection r2 _ _ _))).sub
      (Weight.total fun _ => (h.connection r1 _ _ _).mul (h.connection r2 _ _ _))).sub
      (h.connectionD _ _ _ _)

/-- No conditions on neighboring metric values or momenta are needed. -/
theorem curvature (h : MetricScale s x y t) : Weight s x y t 6 potential := by
  have hz : Fixed s (.coeff 0) := fun _ _ _ => rfl
  exact (hz.weight x y t 6).sub (Weight.total fun i => Weight.total fun j =>
    (h.cofactor i j).weight (h.ric i j))

theorem density (h : MetricScale s x y t) : Weight s x y t 6 (.add kinetic potential) :=
  ((kinetic_fixed s).weight x y t 6).add h.curvature

theorem smear (h : MetricScale s x y t) (f : R) {u v : Raw n}
    (hu : centered s u) (hv : centered s v) :
    mixed s x (normal f) u v =
      sample n f s * t^6 * mixed s y (normal 1) u v := by
  have hcoeff (g : R) : Fixed s (.coeff g) := fun _ _ _ => rfl
  rw [normal, normal, (hcoeff f).mixed_left x hu hv, (hcoeff 1).mixed_left y hu hv,
    h.density _ _ hu hv, read_coeff, read_coeff, map_one, one_mul, sample, mul_assoc]

end MetricScale

#print axioms MetricScale
#print axioms kinetic_fixed
#print axioms MetricScale.curvature
#print axioms MetricScale.density
#print axioms MetricScale.smear

end ADM.Split.FlatPair.Conformal

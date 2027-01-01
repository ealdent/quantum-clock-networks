import DiffJetLinear
import DiffJetRegularity
import PeriodicSpace

/-! # The mean and eighth derivative chart on periodic lifts of the three-torus -/
noncomputable section
namespace ADM.DiffJet
open Finset Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 220000

namespace Three
open TorusSpace

/-- Smooth 2π-periodic displacement fields on the covering space. -/
abbrev Field := Fin 3 → R

def vector (a : Field) (x : Point) : Point := fun i => eval x (a i)
def mean (a : Field) : Point := fun i => avg (a i)
def lift (a : Field) (x : Point) : Point := x + vector a x

theorem vector_smooth (a : Field) : ContDiff ℝ ∞ (vector a) :=
  contDiff_pi.mpr fun i => smooth (a i)

theorem lift_smooth (a : Field) : ContDiff ℝ ∞ (lift a) := contDiff_id.add (vector_smooth a)

theorem lift_at (a : Field) (x : Point) (n : ℕ) : ContDiffAt ℝ n (lift a) x :=
  (lift_smooth a).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)

theorem vector_period (a : Field) (x : Point) (i : Fin 3) :
    vector a (x + (2 * Real.pi) • TorusSpace.axis i) = vector a x :=
  funext fun j => periodic (a j) i x

theorem lift_period (a : Field) (x : Point) (i : Fin 3) :
    lift a (x + (2 * Real.pi) • TorusSpace.axis i) =
      lift a x + (2 * Real.pi) • TorusSpace.axis i := by
  rw [lift,vector_period,lift,add_right_comm]

def compose (b a : Field) : Field := fun i => a i +
  ⟨fun x => eval (lift a x) (b i),
    (smooth (b i)).comp (lift_smooth a), by
      intro j x
      simp only [lift_period]
      exact periodic (b i) j _⟩

theorem lift_compose (b a : Field) : lift (compose b a) = lift b ∘ lift a := by
  funext x i
  change x i + eval x (compose b a i) = (x i + eval x (a i)) + eval (lift a x) (b i)
  rw [compose,map_add,add_assoc]
  rfl

theorem lift_path (a : Field) (t : ℝ) : lift (t • a) = path (vector a) t := by
  funext x i
  change x i + eval x (t • a i) = x i + t • eval x (a i)
  rw [map_smul]

theorem mean_path (a : Field) (t : ℝ) : mean (t • a) = t • mean a :=
  funext fun i => map_smul avg t (a i)

/-- Assumption on the derivative of each lift. No choice of an inverse field is needed. -/
def Regular (a : Field) : Prop := ∀ x, (fderiv ℝ (lift a) x).IsInvertible

/-- The three diagonal evaluations on the full eighth derivative. -/
def axes : (Point [×8]→L[ℝ] Point) →L[ℝ] Point :=
  ∑ j : Fin 3, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 8 => Point)
    Point (fun _ => TorusSpace.axis j)

theorem axes_apply (A : Point [×8]→L[ℝ] Point) :
    axes A = ∑ i : Fin 3, A (fun _ => TorusSpace.axis i) := by
  rw [axes,ContinuousLinearMap.sum_apply]
  rfl

def coordinate (a : Field) (x : Point) : Point := mean a + axes (localTerm 4 8 (lift a) x)

theorem coordinate_zero (x : Point) : coordinate 0 x = 0 := by
  have l : lift 0 = id := by
    funext x i
    change x i + eval x 0 = x i
    rw [map_zero,add_zero]
  have m : mean 0 = 0 := funext fun _ => map_zero avg
  rw [coordinate,l,m,localTerm_id _ (by decide) (by decide),map_zero,zero_add]

/-- Equality with the mean plus the three actual factorial-scaled Taylor coefficients. -/
theorem coordinate_axis {a : Field} {x : Point} {u : Point → Point}
    (h : Inverts 4 x (lift a) u) :
    coordinate a x = mean a + ∑ j : Fin 3, axis 4 8 (lift a) u x (TorusSpace.axis j) := by
  rw [coordinate,h.localTerm_eq (by decide),axes_apply]
  simp_rw [axis_eq 4 (lift_at a x 8) u _ (by decide)]

/-- The correction uses order four of the dynamic lift a and order eight of the
left translation b, besides the finite-dimensional mean difference. -/
theorem change {a b : Field} (ha : Regular a) (hb : Regular b) (x : Point) :
    coordinate (compose b a) x - coordinate a x =
      mean (compose b a) - mean a +
      axes (shiftTable 4 8 (x,jets 4 (lift a) x,jets 8 (lift b) (lift a x))) := by
  rw [coordinate,coordinate,lift_compose,← shift_factor (lift_at a x 4)
    (lift_at b (lift a x) 8) (by decide) (by decide),
    ← displacement_eq (lift_at a x 8) (lift_at b (lift a x) 8) (ha x)
      (hb _) (by decide) (by decide) (by decide),map_sub]
  abel

/-- Pointwise first variation along every smooth periodic displacement. -/
theorem coordinate_rate (a : Field) (x : Point) :
    HasDerivAt (fun t : ℝ => coordinate (t • a) x)
      (mean a + axes (iteratedFDeriv ℝ 8 (vector a) x)) 0 := by
  have hv : ContDiffAt ℝ 8 (vector a) x := (vector_smooth a).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  have d := localTerm_rate (n := 8) (k := 4) hv (by decide) (by decide)
  have r := axes.hasFDerivAt.comp_hasDerivAt 0 d
  have p : HasDerivAt (fun t : ℝ => t • mean a) (mean a) 0 := by
    simpa only [one_smul,id_eq] using (hasDerivAt_id (0:ℝ)).smul_const (mean a)
  simp only [coordinate,mean_path,lift_path]
  exact p.fun_add r

#print axioms lift_compose
#print axioms coordinate_axis
#print axioms coordinate_zero
#print axioms change
#print axioms coordinate_rate
end Three
end ADM.DiffJet

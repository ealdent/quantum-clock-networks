import TorusStaticScaling
import TorusStaticKinSharp
import TorusStaticMass

/-! # A constant positive kinetic weight and a lower bound after applying the constraints -/
noncomputable section
namespace ADM.Quantum.Osgood.Static
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler LatticeLift LatticeReduced
open LatticeChart (Complement Mcost scalarEq vectorEq shifted)
open LatticeAtlas (Free)
open TorusModuli (Hom uniform)
open TorusAtlas (Atlas Ball Coord frame frame_free line)
open TorusAtlas.Clip (Window domain domain_iff)
open EinsteinKinetic (MatJet)
open Real (exp)
variable {s c a r : ℝ} {u : Atlas s c} {e : Hom} {x p : Coord}

open TorusLapse (Cap)
open TorusAtlas (param weaken)
def weight (u : Atlas s c) (r : ℝ) (e : Hom) := eval 0 (g (center u e r)).w

theorem cap_q (u : Atlas s c) (r : ℝ) (e : Hom) (y : Point) :
    Cap y (g (center u e r)).q 2 := by
  rw [center,u.metric]
  exact ((Cap.delta y).plus (u.cap _ y)).le (by norm_num)

theorem row {B : Tensor R} {y : Point} (h : Cap y B 2) (i : I) :
    ∑ j, |eval y (B i j)| ≤ 6 := by
  calc
    _ ≤ ∑ _j : I, (2:ℝ) := Finset.sum_le_sum fun j _ => h i j
    _ = _ := by simp [I]; norm_num

theorem inv_density (z : Q) (y : Point) : eval y (g z).w = (eval y (g z).v)⁻¹ := by
  have he := congrArg (eval y) (g z).volume
  rw [map_mul,map_one] at he
  exact eq_inv_of_mul_eq_one_right he

theorem weight_pos (u : Atlas s c) (r : ℝ) (e : Hom) : 0 < weight u r e := by
  rw [weight,inv_density]
  exact inv_pos.mpr (g_positive _ _)

theorem weight_le (u : Atlas s c) (r : ℝ) (e : Hom) : weight u r e ≤ 2 :=
  (le_abs_self _).trans (u.bounds.inv.eval (param s u.t (weaken (staticState r e))) 0)

variable (hd : Ball s u.t (staticState r e))
include hd

theorem weight_lower (he : ‖e‖ ≤ 1/768000) : 1/2 ≤ weight u r e := by
  rw [weight,inv_density,← one_div]
  exact one_div_le_one_div_of_le (g_positive _ _)
    ((le_abs_self _).trans ((TorusStaticCurv.center_geometry hd he).2 0))

theorem density : (g (center u e r)).w = weight u r e • (1:R) := by
  let z := center u e r
  apply eval_ext
  intro y
  have hq : shifted y (g z).q = (g z).q := by
    dsimp only [z]
    rw [metric hd,LatticeChart.shifted_add,LatticeChart.shifted_delta,
      TorusAtlas.Homogeneous.uniform_shift]
  have he : eval (0+y) (g z).v = eval 0 (g z).v := by
    change Real.sqrt (eval (0+y) (det (g z).q)) = Real.sqrt (eval 0 (det (g z).q))
    conv_rhs => rw [← hq]
    rfl
  rw [zero_add] at he
  rw [map_smul,map_one,smul_eq_mul,mul_one,weight,inv_density,inv_density,he]

theorem weighted (B : Tensor R) :
    avg (kinetic (center u e r) B) =
      weight u r e * avg (kin (g (center u e r)).q B B) := by
  rw [kinetic,density hd,smul_mul_assoc,one_mul,map_smul,smul_eq_mul]

theorem nonnegative (x p : Coord) :
    0 ≤ avg (kinetic (center u e r) (response u r e x p)) := by
  rw [weighted hd]
  exact mul_nonneg (weight_pos _ _ _).le (TorusStaticKin.kinetic_nonneg _ (constant hd)
    _ (response_sym hd x p) (transverse hd x p) (trace_mean hd x p))

#print axioms cap_q
#print axioms row
#print axioms inv_density
#print axioms weight_pos
#print axioms weight_le
#print axioms weight_lower
#print axioms density
#print axioms weighted
#print axioms nonnegative

end ADM.Quantum.Osgood.Static

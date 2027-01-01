import TorusStaticCurvMetric
import TorusStaticResponse

/-! # Static curvature in the nonlinear torus atlas

The same coefficient controls all shape paths with the given base metric
and the given configuration direction. The smallness check is made only
at the base point, in the five homogeneous shear coordinates. -/
noncomputable section
namespace ADM.Quantum.TorusStaticCurv
open TorusSpace Filter Finset
open scoped Topology
open EinsteinVertex (gradient raised)
open LatticeReduced (connectionLinear)
open TorusLapse (Cap)
open LatticeAtlas (Free)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 900000

open Osgood (staticState)
open Osgood.Static (center shape shape_zero)
open TorusModuli (Hom)
open TorusAtlas (Atlas Ball Coord frame frame_free)
variable {s c r : ℝ} {u : Atlas s c} {e : Hom}

theorem energy_pair (X : Tensor R) :
    energy X = ∑ k, avg (pair (dT chart k X) (dT chart k X)) := by
  rw [energy,gradSq,map_sum]

theorem gradient_zero {X : Tensor R} (hc : ∀ i j k, chart.d k (X i j) = 0) :
    gradient X = 0 := by
  funext k i j
  exact hc i j k

theorem coeff_of_constant (z : Q) {X : Tensor R} (hc : gradient X = 0) :
    coeff z X = 0 := by
  have h : connectionLinear X = 0 := by
    funext k i j
    simp [connectionLinear,EinsteinVertex.first,hc]
  simp [coeff,h,raised,EinsteinVertex.contract_eq]

theorem coeff_zero (z : Q) : coeff z 0 = 0 :=
  coeff_of_constant z (gradient_zero (by simp))

theorem coeff_smul (z : Q) (X : Tensor R) (a : ℝ) :
    coeff z (a • X) = a^2 * coeff z X := by
  simp only [coeff,connectionLinear,EinsteinVertex.gradient_smul,EinsteinVertex.first_mul,
    EinsteinVertex.raised_mul₂,EinsteinVertex.contract_mul₂,EinsteinVertex.contract_mul₃,
    ← Algebra.smul_def,map_smul,smul_eq_mul,sq,mul_assoc]

theorem uniform_cap (e : Hom) (x : Point) :
    Cap x (TorusModuli.uniform e) (3*‖e‖) := by
  let A := TorusModuli.matrix e
  have h (i : Fin 5) : e i * e i ≤ ‖e‖^2 := by
    have he := norm_le_pi_norm e i
    rw [Real.norm_eq_abs] at he
    simpa only [sq_abs,← sq] using pow_le_pow_left₀ (abs_nonneg _) he 2
  have hp : pair A A ≤ (3*‖e‖)^2 := by
    rw [TorusModuli.matrix_pair]
    refine (sum_le_sum (fun i _ => h i)).trans ?_
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    nlinarith [sq_nonneg ‖e‖]
  intro i j
  simp only [TorusModuli.uniform,map_smul,map_one,smul_eq_mul,mul_one]
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ 3*‖e‖)
  rw [sq_abs,sq]
  exact ((single_le_sum (f := fun k => A i k * A i k) (fun _ _ => mul_self_nonneg _)
    (mem_univ j)).trans (single_le_sum (f := fun l => ∑ k, A l k * A l k)
      (fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _) (mem_univ i))).trans hp

theorem center_cap (hd : Ball s u.t (staticState r e)) (x : Point) :
    Cap x ((g (center u e r)).q - delta) (3*‖e‖) := by
  rw [Osgood.Static.metric hd,add_sub_cancel_left]
  exact uniform_cap e x

/-- The same shear bound also controls inverse and volume entries
separately, as needed for the scalar-curvature variation. -/
theorem center_geometry (hd : Ball s u.t (staticState r e)) (he : ‖e‖ ≤ 1/768000) :
    (∀ y i j, |eval y ((g (center u e r)).b i j)| ≤ 2) ∧
    (∀ y, |eval y (g (center u e r)).v| ≤ 2) := by
  have hr : 3*‖e‖ ≤ 1/12 := by linarith
  constructor
  · intro y
    have hb := (inverse_bound (center_cap hd y) hr).plus (Cap.delta y)
    rw [sub_add_cancel] at hb
    exact hb.le (by linarith)
  · intro y
    have hv := volume_bound (center_cap hd y) hr
    rw [map_sub,map_one] at hv
    exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp hv).1,(abs_le.mp hv).2])

theorem shape_expansion (hd : Ball s u.t (staticState r e)) (x p : Coord) :
    ContinuousAt (fun t => coeff (shape u r e x p t) (frame x)) 0 ∧
      ∀ᶠ t : ℝ in 𝓝 0, EinsteinVertex.action (shape u r e x p t) =
        t^2 * coeff (shape u r e x p t) (frame x) := by
  apply expansion (frame_free x).sym
  · rw [shape_zero]
    exact gradient_zero (Osgood.Static.constant hd)
  · rw [shape_zero]
    exact Osgood.Static.affine hd x p

theorem shape_limit (hd : Ball s u.t (staticState r e)) (x p : Coord) :
    Tendsto (fun t : ℝ => EinsteinVertex.action (shape u r e x p t) / t^2)
      (𝓝[≠] 0) (𝓝 (coeff (center u e r) (frame x))) := by
  rw [← shape_zero u r e x p]
  apply action_limit (frame_free x).sym
  · rw [shape_zero]
    exact gradient_zero (Osgood.Static.constant hd)
  · rw [shape_zero]
    exact Osgood.Static.affine hd x p

theorem center_bounds (hd : Ball s u.t (staticState r e)) (he : ‖e‖ ≤ 1/768000) (x : Coord) :
    1/8 * energy (frame x) ≤ -coeff (center u e r) (frame x) ∧
      -coeff (center u e r) (frame x) ≤ 1/2 * energy (frame x) :=
  bounds_of_metric (frame_free x) fun y => (center_cap hd y).le (by linarith)

#print axioms expansion
#print axioms quadratic_eq
#print axioms bounds
#print axioms bounds_of_metric
#print axioms energy_pair
#print axioms coeff_zero
#print axioms coeff_smul
#print axioms uniform_cap
#print axioms center_geometry
#print axioms shape_expansion
#print axioms shape_limit
#print axioms center_bounds
end ADM.Quantum.TorusStaticCurv

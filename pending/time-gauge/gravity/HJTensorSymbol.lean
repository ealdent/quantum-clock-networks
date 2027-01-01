import HJMovingLimit
import HJTensorQuadratic

/-!
# Canonical tensor directions and the actual ADM symbol limit

A translated momentum has a Hessian contribution in its tangent map.
That term cancels in the canonical alternating pairing. The mixed
coordinate-momentum term is computed on the actual configuration curve,
including the motion of the metric dilation vector.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

def movedTangent (c : ℝ) (z : Q) (v p : Fields J) : Fields J :=
  c • hessianAt z volume v + p

theorem movedMomentum_deriv (c : ℝ) (z : Q) (p v r w : Fields J) :
    HasDerivAt (fun t : ℝ =>
      pairing (movedMomentum c (region.move z v t) (p + t • r)) w)
      (pairing (movedTangent c z v r) w) 0 := by
  have e : HasDerivAt (fun t => pairing (momentumAt (region.move z v t) volume) w)
      (pairing (hessianAt z volume v) w) 0 := hessianAt_deriv z volume v w
  have a := ((hasDerivAt_id' (0:ℝ)).mul_const (pairing r w)).const_add (pairing p w)
  rw [one_mul] at a
  simp only [movedMomentum, movedTangent, map_add, LinearMap.add_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  exact (e.const_mul c).add a

theorem characteristic_canonical (c : ℝ) (z : Q) (v w p r : Fields J) :
    pairing (movedTangent c z w r) v - pairing (movedTangent c z v p) w =
      pairing r v - pairing p w := by
  have e : pairing (hessianAt z volume w) v = pairing (hessianAt z volume v) w :=
    hessianAt_symm z volume w v
  simp only [movedTangent, map_add, LinearMap.add_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, e]
  ring

private theorem dilation_line (z : Q) (v : Fields J) (hv : v none = 0)
    (hs : project region.flip v = v) :
    ∀ᶠ t : ℝ in 𝓝 0,
      metricDilation.X (region.move z v t) = metricDilation.X z + t • v := by
  filter_upwards [region.near z.val z.property v] with t ht
  have e : (region.move z v t).val = z.val + t • v := by
    rw [Region.move, dif_pos ht]
    simp only [hs]
  rw [dilation_X, dilation_X]
  funext j
  cases j with
  | none =>
    change (0 : R) = 0 + t • v none
    rw [hv, smul_zero, add_zero]
  | some i => exact congrFun e (some i)

variable (s : ℝ) (k : ℕ) (b d : ℝ) (hk : 0 < k) (hu : b^2+d^2 = 1)

include hk hu

theorem tensor_canonical (c x p y r : ℝ) :
    let z := rescale s background
    let v := stretch s (polarizedMode k b d)
    let P := tensorDual s k b d
    pairing (movedTangent c z (y • v) (r • P)) (x • v) -
      pairing (movedTangent c z (x • v) (p • P)) (y • v) = x*r - y*p := by
  dsimp only
  rw [characteristic_canonical]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, tensorDual_unit s k b d hk hu]
  ring

theorem tensor_drift (x p : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0,
      pairing (t • p • tensorDual s k b d)
        (metricDilation.X (region.move (rescale s background)
          (x • stretch s (polarizedMode k b d)) t)) = t^2 * p * x := by
  have he : project region.flip (polarizedMode k b d) = polarizedMode k b d :=
    project_pack _ (polarization_sym k b d)
  have hs : project region.flip (x • stretch s (polarizedMode k b d)) =
      x • stretch s (polarizedMode k b d) := by
    rw [map_smul, ← stretch_proj, he]
  have hz : (x • stretch s (polarizedMode k b d)) none = 0 := smul_zero x
  filter_upwards [dilation_line (rescale s background) _ hz hs] with t ht
  rw [ht]
  simp only [map_smul, LinearMap.smul_apply, map_add, smul_eq_mul,
    tensorDual_dilation, tensorDual_unit s k b d hk hu]
  ring

variable {Λ c : ℝ} (hc : c^2 = 16*Λ/3)
include hc

/-- Two-sided limit of the exact shifted Hamiltonian divided by the
square of the perturbation amplitude, with the dilation drift removed. -/
theorem tensor_symbol_limit (x p : ℝ) :
    Tendsto (fun t : ℝ =>
      movingADM Λ c (region.move (rescale s background)
        (x • stretch s (polarizedMode k b d)) t) (t • p • tensorDual s k b d) / t^2)
      (𝓝[≠] 0) (𝓝 (((Real.exp (s/2))^3)⁻¹ * p^2 +
        Real.exp (s/2) * (k:ℝ)^2 * x^2 / 4)) := by
  have e := movingADM_limit hc (scaledOrigin_critical s)
    (x • stretch s (polarizedMode k b d)) (p • tensorDual s k b d)
  rw [tensor_quadratic s k b d hk hu x p] at e
  exact e

/-- Before compensation the mixed term is exactly minus c p x / 2. -/
theorem tensor_symbol_with_drift (x p : ℝ) :
    let q := fun t => region.move (rescale s background)
      (x • stretch s (polarizedMode k b d)) t
    Tendsto (fun t : ℝ =>
      classicalADM Λ (q t) (movedMomentum c (q t) (t • p • tensorDual s k b d)) / t^2)
      (𝓝[≠] 0) (𝓝 (((Real.exp (s/2))^3)⁻¹ * p^2 +
        Real.exp (s/2) * (k:ℝ)^2 * x^2 / 4 - c/2*p*x)) := by
  dsimp only
  have h := (tensor_symbol_limit s k b d hk hu hc x p).sub_const (c/2*p*x)
  refine h.congr' ?_
  filter_upwards [(tensor_drift s k b d hk hu x p).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t e ht
  have tn : t ≠ 0 := ht
  have term : c/2 * (t^2 * p * x) / t^2 = c/2*p*x := by field_simp
  rw [movingADM, e, add_div, term, add_sub_cancel_right]

#print axioms movedMomentum_deriv
#print axioms characteristic_canonical
#print axioms tensor_canonical
#print axioms tensor_drift
#print axioms tensor_symbol_limit
#print axioms tensor_symbol_with_drift
end ADM.Quantum.HJ

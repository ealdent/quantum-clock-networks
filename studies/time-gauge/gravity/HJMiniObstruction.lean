import HJMiniHarmonic

/-!
# The spatial obstruction for a projected but uncorrected momentum

Neither the volume projection nor the coordinate Jacobian removes the
twice-frequency source. This is a test of this particular momentum ansatz.
-/

noncomputable section
namespace ADM.Quantum.HJ.Mini
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

variable (α : ℝ) (k : ℕ) (b d : ℝ) (hk : 0 < k) (hu : b^2+d^2 = 1)
include hk hu

theorem double_response :
    let v := polarizedMode k b d
    ∀ᶠ u : ℝ in 𝓝 0, ∀ P p : ℝ,
      pairing (momentum α P v u p) ((tangent (doubleShift k)).X (point α v u)) =
        u*p / jac v u * ((k : ℝ)/2) := by
  dsimp only
  filter_upwards [spatial_exact α k b d hk hu] with u he P p
  rw [he P p (doubleShift k), source_pairing k b d hk hu]

theorem spatial_iff :
    let v := polarizedMode k b d
    ∀ᶠ u : ℝ in 𝓝 0, ∀ P p : ℝ,
      (∀ X, pairing (momentum α P v u p) ((tangent X).X (point α v u)) = 0) ↔ u*p = 0 := by
  dsimp only
  filter_upwards [double_response α k b d hk hu, spatial_exact α k b d hk hu,
    jac_ne (polarizedMode k b d)] with u h₂ he hj P p
  constructor
  · intro h
    have ht := h (doubleShift k)
    rw [h₂] at ht
    by_contra hn
    exact (mul_ne_zero (div_ne_zero hn hj) (by positivity)) ht
  · intro h X
    rw [he, h, zero_div, zero_mul]

theorem double_limit (P x p : ℝ) :
    let v := polarizedMode k b d
    Tendsto (fun t : ℝ =>
      pairing (momentum α P v (t*x) (t*p)) ((tangent (doubleShift k)).X (point α v (t*x)))
        / t^2) (𝓝[≠] 0) (𝓝 (x*p*((k : ℝ)/2))) := by
  dsimp only
  have ht := (jac_limit (polarizedMode k b d)).comp (parameter_limit x)
  have h := ((tendsto_const_nhds (x := x*p)).div ht one_ne_zero).mul_const ((k : ℝ)/2)
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [(parameter_limit x).eventually (double_response α k b d hk hu),
    (parameter_limit x).eventually (jac_ne (polarizedMode k b d)),
    self_mem_nhdsWithin] with t he hj hn
  have hn' : t ≠ 0 := hn
  simp only [Pi.div_apply, Function.comp_apply, he]
  field_simp

#print axioms double_response
#print axioms spatial_iff
#print axioms double_limit

end ADM.Quantum.HJ.Mini

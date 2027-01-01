import MellinBoundaryHilbert
import ExpandingVisit

/-! # Physical sections and the relational detector from scalar boundary data -/
noncomputable section
namespace ADM.Quantum.Response.Mellin
open TorusSpace Wheeler HJ Retarded
open HalfFock (embed P)
open HalfFock.Oscillator (amp)
open HalfFock.Oscillator.Profile (excited state_norm excited_norm)
open ShapeTime (Regular reference)
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1200000

variable {m c : ℝ} {z : Q}

open Moving (phaseAt detector)
open HalfFock.Oscillator.Profile.Readout (probability probability_formula)
open Filter
open scoped Topology

/-- The same unnormalized coefficients b,d can be used across geometries.
The normalized excitation coefficient then carries a shape factor. -/
def rawSection (m c : ℝ) (b d : ℂ) : Moving.Family :=
  fun y => Moving.pair m c reference b (d * (normalization m y : ℂ)) y

theorem rawSection_at (hm : 0 < m) (hc : c ≠ 0) (hz : Regular z) (b d : ℂ) (h : R) :
    (rawSection m c b d z).val h =
      b + d * value m (rateH c) (fixed z (amp m • (nu z * h))) :=
  (boundary_raw hm hc hz b d h).symm

theorem rawSection_solves (m : ℝ) (hc : c ≠ 0) (hz : Regular z) (b d : ℂ) :
    Moving.Solves m c z (rawSection m c b d) := by
  have hi : Moving.Invariant m c z (fun y => d * (normalization m y : ℂ)) := by
    intro v A k
    simpa only [mul_zero] using (normalization_invariant m hc hz k).const_mul d
  exact ((Moving.ground m c z).constant b).add (((Moving.intrinsic c hz).first hc m).scale hi)

theorem rawSection_norm (m c : ℝ) (hz : Regular z) (b d : ℂ) :
    ‖embed (rawSection m c b d z)‖ ^ 2 =
      ‖b‖ ^ 2 + ‖d‖ ^ 2 * normalization m z ^ 2 := by
  rw [rawSection,Moving.pair_norm m c (U := reference) (ShapeTime.reference_pos hz),
    norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

/-- A pointwise asymptotic statement on actual configurations recovers
a unique polynomial. It does not require the approximants to be polynomials. -/
theorem rawSection_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    (hm : 0 < m) (hc : c ≠ 0) (hz : Regular z) (b d : ℂ) {F : ι → Q → ℂ}
    (hf : ∀ φ, Tendsto (fun i => F i (fixed z φ)) l
      (𝓝 (b + d * value m (rateH c) (fixed z φ)))) (p : P) :
    (∀ h, Tendsto (fun i => F i (fixed z (amp m • (nu z * h)))) l (𝓝 (p.val h))) ↔
    p = rawSection m c b d z := by
  constructor
  · intro h
    apply HalfFock.ext
    intro x
    rw [rawSection_at hm hc hz]
    exact tendsto_nhds_unique (h x) (hf _)
  · rintro rfl h
    rw [rawSection_at hm hc hz]
    exact hf _

/-- The detector remains fixed while the time of the geometry varies.
The Born interpretation applies to nonzero preparations. -/
theorem boundary_detector (hm : 0 < m) (hc : c ≠ 0) (hz : Regular z)
    (b d : ℂ) (s : ℝ) :
    probability (detector (reference z))
      (embed (recovered hm hc (Moving.visit_regular c s hz) b d)) =
      ‖b + conj (phaseAt m s) * d‖ ^ 2 / (2 * (‖b‖ ^ 2 + ‖d‖ ^ 2)) := by
  have hp := ShapeTime.reference_pos (Moving.visit_regular c s hz)
  rw [←Moving.visit_detector m s hc hz,
    probability_formula (Moving.hand_ne m c (U := reference) hp s),
    Moving.hand_norm m c (U := reference) hp,recovered_norm,recovered_eq,Moving.hand,
    Moving.pair_inner m c (U := reference) hp,map_one,one_mul]

theorem boundary_hand (hm : 0 < m) (hc : c ≠ 0) (hz : Regular z) (s t : ℝ) :
    probability (detector (reference z))
      (embed (recovered hm hc (Moving.visit_regular c s hz) 1 (phaseAt m t))) =
      (1 + Real.cos (m*(t-s))) / 2 := by
  rw [recovered_eq]
  exact Moving.intrinsic_probability m s t hc hz

#print axioms rawSection_at
#print axioms rawSection_solves
#print axioms rawSection_norm
#print axioms rawSection_limit
#print axioms boundary_detector
#print axioms boundary_hand
end ADM.Quantum.Response.Mellin

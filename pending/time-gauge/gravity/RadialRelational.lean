import RadialClock

/-!
# Relational data on the zero-deformation patch

Here φ is a spatial label with w=φ′/b nonzero. P=p/b gives the time
label. Amplitudes below are ratios of canonical densities. At β=0 a
nondegenerate spacetime metric cannot be inferred from this bracket.
-/
noncomputable section
namespace Radial.Clock
open Polymer Gradient Real

/-- Variation of w=φ′/b. On the patch δφ=S w, so the first two
terms differentiate this product. The last term varies b. -/
def wRate (P w P1 w1 : ℝ) (N : Lapse) (S : Shift) : ℝ :=
  let j := patch P w P1 w1
  S.d * w + S.s * w1 + w * ((grad (data critical 1 j) j N).k + (gradD j S).k)

theorem w_rate (P w P1 w1 : ℝ) (N : Lapse) (S : Shift) :
    wRate P w P1 w1 N S = -P * N.n * w + S.s * w1 := by
  simp only [wRate, normal_patch, gradD]
  ring

/-- A = (p² + 2 b²)/(φ′)² in the original coordinate. -/
def amplitude (P w : ℝ) := (2 + P ^ 2) / w ^ 2

def delta (P w dP dw : ℝ) : ℝ :=
  (2 * P * dP * w ^ 2 - (2 + P ^ 2) * (2 * w * dw)) / (w ^ 2) ^ 2

theorem amplitude_derivative {P w : ℝ → ℝ} {x dP dw : ℝ}
    (hp : HasDerivAt P dP x) (hw : HasDerivAt w dw x) (nw : w x ≠ 0) :
    HasDerivAt (fun y => amplitude (P y) (w y)) (delta (P x) (w x) dP dw) x := by
  convert (((hp.fun_pow 2).const_add 2).div (hw.fun_pow 2) (pow_ne_zero 2 nw)) using 1
  simp [delta]

/-- Compare at the same scalar label φ. A radial slide δφ/w moves the
sample point and must be subtracted from the local change. The result
is zero for arbitrary lapse and shift, including their derivatives. -/
theorem at_fixed_label (P w P1 w1 : ℝ) (nw : w ≠ 0) (N : Lapse) (S : Shift) :
    let R := readings (patch P w P1 w1) N S
    delta P w R.1 (wRate P w P1 w1 N S) - (R.2 / w) * delta P w P1 w1 = 0 := by
  simp only [patch_rates, w_rate, delta]
  field_simp
  ring

/-- Once both labels are specified, the squared density ratio (b/φ′)²
follows from the invariant amplitude and the time reading alone. -/
theorem relation (P w : ℝ) (nw : w ≠ 0) :
    1 / w ^ 2 = amplitude P w / 2 * cos (√2 * time P) ^ 2 := by
  have h₂ : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : (0 : ℝ) < √2 := by positivity
  have hs' : 0 < 1 + (P / √2) ^ 2 := by positivity
  unfold time amplitude
  rw [mul_div_cancel₀ _ hs.ne', cos_neg, cos_arctan, div_pow, Real.sq_sqrt hs'.le, div_pow, h₂]
  field_simp

/-- The relational amplitude can differ even at identical time readings.
Both choices of scalar gradient satisfy both constraints by `solves`. -/
theorem distinct : amplitude 0 1 ≠ amplitude 0 2 := by norm_num [amplitude]

/-! ## An explicit normal gauge orbit

Use unit lapse and zero shift. The patch equations are b′=p, p′=-2b,
where the primes in this paragraph denote differentiation in the flow
parameter, not in space. Take φ=x, p(0)=0, b(0)=B>0. -/

def bOrbit (B x : ℝ) := B * cos (√2 * x)
def pOrbit (B x : ℝ) := -√2 * B * sin (√2 * x)

theorem orbit_derivatives (B x : ℝ) :
    HasDerivAt (bOrbit B) (pOrbit B x) x ∧ HasDerivAt (pOrbit B) (-2 * bOrbit B x) x := by
  have hy := (hasDerivAt_id' x).const_mul (√2 : ℝ)
  constructor
  · convert (hy.cos.const_mul B) using 1
    unfold pOrbit
    ring
  · convert (hy.sin.const_mul (-√2 * B)) using 1
    unfold bOrbit
    linear_combination (B * cos (√2 * x)) * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))

theorem orbit (B x : ℝ) (hB : 0 < B) (hx : √2 * x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    let j := patch (pOrbit B x / bOrbit B x) (1 / bOrbit B x) 0 0
    0 < bOrbit B x ∧ momentum j = 0 ∧ H critical 1 j = 0 ∧
      beta critical j = 0 ∧ time j.P = x ∧ amplitude j.P j.w = 2 * B ^ 2 := by
  have hc := cos_pos_of_mem_Ioo hx
  have hs : (0 : ℝ) < √2 := by positivity
  have hb : 0 < bOrbit B x := mul_pos hB hc
  have he : pOrbit B x / bOrbit B x / √2 = -tan (√2 * x) := by
    unfold pOrbit bOrbit
    rw [tan_eq_sin_div_cos]
    field_simp
  obtain ⟨h₁,h₂,h₃,_⟩ := solves (pOrbit B x / bOrbit B x) (1 / bOrbit B x) 0 0
  refine ⟨hb, h₁, h₂, h₃, ?_, ?_⟩
  · simp only [time, patch, he, arctan_neg, arctan_tan hx.1 hx.2, neg_neg]
    field_simp
  · simp only [amplitude, patch, pOrbit, bOrbit]
    field_simp
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linear_combination 2 * sin_sq_add_cos_sq (√2 * x)

#print axioms w_rate
#print axioms amplitude_derivative
#print axioms at_fixed_label
#print axioms relation
#print axioms distinct
#print axioms orbit_derivatives
#print axioms orbit

end Radial.Clock

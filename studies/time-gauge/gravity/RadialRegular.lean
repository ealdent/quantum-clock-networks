import RadialMass
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A timelike scalar and a changing mass on a regular branch

Use the ordinary Lorentzian Einstein metric of the transformed fields
on a patch with d=cos(λk)>0. The recombination in Radial.Polymer gives
Einstein lapse dN and scaled coordinate shift S+t g r²u N, scaled here
with the original b. The following is a local initial-data calculation,
without any existence assertion for the full time evolution.
-/
noncomputable section
namespace Radial.Regular
open Real Gradient Polymer Clock Mass

/-- Eq. (40), using the mass in Eq. (39) of arXiv:2106.07595v2. -/
theorem beta_mass (a : Param) (j : Jet) (hr : a.r ≠ 0) (ht : a.c + a.t * a.F = 1) :
    beta a j = 1 + a.t * (1 - 2 * mass a j / a.r) := by
  simp only [mass, beta, factor]
  field_simp
  linear_combination ht

/-- The two scalar rates reduce exactly to the recombined Einstein
ones with f=sin(λk)/λ and d=cos(λk). -/
theorem einstein_rates (a : Param) (j : Jet) {f d : ℝ}
    (hg : a.g = f * d) (hc : a.c = d ^ 2) (n s : ℝ) :
    let shift := s + a.t * a.g * a.r ^ 2 * j.u * n
    rates a j n s = (d * n * f + shift * j.u, d * n * (d * j.T / a.r) + shift * j.w) := by
  simp only [rates, factor, hg, hc, Prod.mk.injEq]
  constructor <;> ring

/-- Lorentzian gradient norms in the Einstein metric of the transformed
data. The spatial inverse metric is c r²/b². -/
def radiusNorm (a : Param) (j : Jet) := a.c * a.r ^ 2 * j.u ^ 2 - a.F
def fieldNorm (a : Param) (j : Jet) := a.c * (a.r ^ 2 * j.w ^ 2 - j.T ^ 2 / a.r ^ 2)

/-- r=x>0, b=x/√2, φ=0, π=b, p=0, k=π/4, λ=1 and V=0. -/
def model (x : ℝ) : Param := ⟨x,1,1/2,1/2,1/2,0,0,0⟩
def sample (x : ℝ) : Jet := ⟨0,1,√2 / x,0,0,0,0,-2 / x ^ 3,0⟩

theorem periodic_model (x : ℝ) :
    periodic x 1 (Real.pi / 4) 0 0 0 = model x ∧ 0 < cos (Real.pi / 4) := by
  have h₂ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp only [model, periodic, one_mul, div_one, one_pow, sin_pi_div_four,
    cos_pi_div_four, div_pow, h₂, Param.mk.injEq]
  have hp : 0 < √2 / (2:ℝ) := by positivity
  have hq : √2 / 2 * (√2 / 2) = (1:ℝ)/2 := by linear_combination (1/4) * h₂
  norm_num [hq, hp]

/-- Realize the data along the normalized radial coordinate s. -/
def radius (s : ℝ) := √(2 * √2 * s)

theorem realized {s : ℝ} (hs : 0 < s) :
    Curve (fun y => model (radius y)) (fun y => sample (radius y)) s
      (Polymer.spatial (model (radius s)) (sample (radius s))) := by
  have hr : 0 < radius s := by unfold radius; positivity
  have hr' : HasDerivAt radius (√2 / radius s) s := by
    convert (((hasDerivAt_id' s).const_mul (2 * √2)).sqrt
      (show 2 * √2 * s ≠ 0 by positivity)) using 1
    unfold radius
    ring
  have hu : HasDerivAt (fun y => √2 / radius y) (-2 / radius s ^ 3) s := by
    convert (hasDerivAt_const s (√2)).div hr' hr.ne' using 1
    field_simp
    linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨⟨hr', hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hu, hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  all_goals simp only [model, Polymer.spatial, sample, mul_zero]
  all_goals exact hasDerivAt_const _ _

/-- The same field is an admissible time label throughout this initial
slice. The radius has spacelike gradient, the scalar timelike gradient. -/
theorem initial {x : ℝ} (hx : 0 < x) :
    let a := model x
    let j := sample x
    momentum j = 0 ∧ H a 1 j = 0 ∧ beta a j = 3/2 ∧ mass a j = x/4 ∧
    radiusNorm a j = 1/2 ∧ fieldNorm a j = -1 / (2 * x ^ 2) ∧ det a j ≠ 0 := by
  have h₂ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp only [momentum, H, beta, factor, mass, radiusNorm, fieldNorm, det, sample, model,
    div_pow, h₂]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | (field_simp; ring1) | (norm_num; positivity)

/-- At fixed r a unit increase in the scalar changes m by -r/2 to
first order. The rate is independent of the lapse and shift derivatives. -/
theorem reading {x : ℝ} (hx : 0 < x) :
    let a := model x
    let j := sample x
    (∃ n s, rates a j n s = (0,1)) ∧
    ∀ N : Lapse, ∀ S : Shift, rates a j N.n S.s = (0,1) →
      response a j N S = -x/2 := by
  obtain ⟨hd,hh,_,_,_,_,hdet⟩ := initial hx
  refine ⟨(labels_iff _ _).mpr hdet 0 1, fun N S h => ?_⟩
  rw [fixed_radius _ _ N S hx.ne' (by norm_num [model]) hd hh h]
  simp only [scalar, model, sample]
  ring

#print axioms beta_mass
#print axioms einstein_rates
#print axioms periodic_model
#print axioms realized
#print axioms initial
#print axioms reading

end Radial.Regular

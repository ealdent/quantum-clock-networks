import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Where a cut of a light ray sits in the JT diamond, and what a cut
   that moves does to a state that is still. Lengths are in units of
   the curvature radius. -/
namespace Cut
open Real

/-! ### The strip

A point of the strip has coordinates τ and σ. `inner` is minus the inner
product of two points in the embedding, with the curvature radius set to
one. It is 1 for two points on one light ray and the hyperbolic cosine of
the distance for two points at spacelike separation. -/

noncomputable def inner (τ₁ σ₁ τ₂ σ₂ : ℝ) : ℝ :=
  (cos τ₁ / cos σ₁) * (cos τ₂ / cos σ₂) + (sin τ₁ / cos σ₁) * (sin τ₂ / cos σ₂)
    - tan σ₁ * tan σ₂

theorem inner_eq (τ₁ σ₁ τ₂ σ₂ : ℝ) (h₁ : cos σ₁ ≠ 0) (h₂ : cos σ₂ ≠ 0) :
    inner τ₁ σ₁ τ₂ σ₂ = (cos (τ₁ - τ₂) - sin σ₁ * sin σ₂) / (cos σ₁ * cos σ₂) := by
  unfold inner
  rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, cos_sub]
  field_simp

/-- Every point lies on the surface. -/
theorem on_surface (τ σ : ℝ) (h : cos σ ≠ 0) : inner τ σ τ σ = 1 := by
  rw [inner_eq τ σ τ σ h h, sub_self, cos_zero]
  have e : 1 - sin σ * sin σ = cos σ * cos σ := by
    have := sin_sq_add_cos_sq σ
    nlinarith
  rw [e]
  field_simp

/-- The point at coordinate distance x along the right ray from the tip
    is at null separation from the tip. The tip is at τ = -a, σ = 0. -/
theorem from_tip (x a : ℝ) (h : cos x ≠ 0) : inner (x - a) x (-a) 0 = 1 := by
  rw [inner_eq _ _ _ _ h (by simp)]
  simp only [sin_zero, mul_zero, sub_zero, cos_zero, mul_one]
  have e : x - a - -a = x := by ring
  rw [e]
  field_simp

/-- It is at null separation from the corner of its own ray. -/
theorem from_near_corner (x a : ℝ) (hx : cos x ≠ 0) (ha : cos a ≠ 0) :
    inner (x - a) x 0 a = 1 := by
  rw [inner_eq _ _ _ _ hx ha, sub_zero, cos_sub]
  field_simp
  ring

/-- **Distance from the line through the two tips.** The line is σ = 0.
    The result is 1 / cos x, so the hyperbolic sine of the distance is
    tan x, the affine distance from the tip (`axis_sinh`). -/
theorem to_axis (τ x : ℝ) (h : cos x ≠ 0) : inner τ x τ 0 = 1 / cos x := by
  rw [inner_eq _ _ _ _ h (by simp)]
  simp

theorem axis_sinh (x : ℝ) (h : cos x ≠ 0) : (1 / cos x) ^ 2 - 1 = tan x ^ 2 := by
  rw [tan_eq_sin_div_cos]
  have := sin_sq_add_cos_sq x
  field_simp
  nlinarith

/-- **Distance from the far corner.** The far corner is at τ = 0, σ = -a. -/
theorem to_far_corner (x a : ℝ) (hx : cos x ≠ 0) (ha : cos a ≠ 0) :
    inner (x - a) x 0 (-a) = 1 + 2 * (tan x * tan a) := by
  rw [inner_eq _ _ _ _ hx (by simpa using ha), sub_zero, cos_sub, sin_neg, cos_neg,
    tan_eq_sin_div_cos, tan_eq_sin_div_cos]
  field_simp
  ring

/-- **The width of the diamond.** Corner to corner, with b = tan a the
    affine length of a ray: the inner product is 1 + 2 b². -/
theorem width (a : ℝ) (ha : cos a ≠ 0) : inner 0 a 0 (-a) = 1 + 2 * tan a ^ 2 := by
  have h := to_far_corner a a ha ha
  rw [sub_self] at h
  rw [h]
  ring

/-- If cosh d = 1 + 2 z b then sinh² (d / 2) = z b. With `to_far_corner`
    and `width`: the affine length of the ray is the hyperbolic sine of
    half the width, and a point at distance d from the far corner has
    affine distance times affine length equal to sinh² (d / 2). -/
theorem half (d p : ℝ) (h : cosh d = 1 + 2 * p) : sinh (d / 2) ^ 2 = p := by
  have e : cosh d = cosh (2 * (d / 2)) := by congr 1; ring
  rw [e, cosh_two_mul, cosh_sq] at h
  linarith

/-! ### Where the paper's label sits

The source paper labels a cut of a ray by v, its distance from the line
through the tips as a fraction of half the width. With half width a, the
cut is at affine distance sinh (v a) and the corner at sinh a. -/

/-- Affine fraction of the cut with label v when the half width is a. -/
noncomputable def fraction (v a : ℝ) : ℝ := sinh (v * a) / sinh a

theorem fraction_ends (a : ℝ) (ha : a ≠ 0) : fraction 0 a = 0 ∧ fraction 1 a = 1 := by
  have h : sinh a ≠ 0 := fun e => ha (sinh_eq_zero.mp e)
  constructor
  · simp [fraction]
  · simp [fraction, h]

/-- **The label is never the affine fraction.** For a cut strictly
    between the ends and a diamond of positive width, sinh (v a) is
    less than v sinh a. -/
theorem below (v a : ℝ) (hv : 0 < v) (hv1 : v < 1) (ha : 0 < a) :
    sinh (v * a) < v * sinh a := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => v * sinh t - sinh (v * t))
      (v * cosh t - cosh (v * t) * v) t := by
    intro t
    have h1 : HasDerivAt (fun t => v * sinh t) (v * cosh t) t :=
      (hasDerivAt_sinh t).const_mul v
    have h2 : HasDerivAt (fun t => sinh (v * t)) (cosh (v * t) * v) t := by
      have inner' : HasDerivAt (fun t : ℝ => v * t) v t := by
        simpa using (hasDerivAt_id t).const_mul v
      exact (hasDerivAt_sinh (v * t)).comp t inner'
    exact h1.sub h2
  have mono : StrictMonoOn (fun t => v * sinh t - sinh (v * t)) (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn
    · intro t ht
      rw [interior_Ici] at ht
      have ht' : (0 : ℝ) < t := ht
      rw [(hd t).deriv]
      have c : cosh (v * t) < cosh t := by
        rw [cosh_lt_cosh, abs_of_pos (mul_pos hv ht'), abs_of_pos ht']
        nlinarith
      nlinarith
  have := mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ha.le) ha
  simp only [sinh_zero, mul_zero, sub_zero] at this
  linarith

theorem fraction_below (v a : ℝ) (hv : 0 < v) (hv1 : v < 1) (ha : 0 < a) : fraction v a < v := by
  unfold fraction
  rw [div_lt_iff₀ (sinh_pos_iff.mpr ha)]
  exact below v a hv hv1 ha

/-- The paper's midpoint in closed form. -/
theorem midpoint (a : ℝ) (ha : a ≠ 0) : fraction (1 / 2) a = 1 / (2 * cosh (a / 2)) := by
  unfold fraction
  have e : a = 2 * (a / 2) := by ring
  have h2 : sinh (a / 2) ≠ 0 := fun h => ha (by have := sinh_eq_zero.mp h; linarith)
  have hc : cosh (a / 2) ≠ 0 := (cosh_pos _).ne'
  have e2 : 1 / 2 * a = a / 2 := by ring
  rw [e2]
  nth_rewrite 2 [e]
  rw [sinh_two_mul]
  field_simp

/-- **The paper's midpoint moves toward the tip as the diamond widens.** -/
theorem midpoint_moves (a₁ a₂ : ℝ) (h₁ : 0 < a₁) (h : a₁ < a₂) :
    fraction (1 / 2) a₂ < fraction (1 / 2) a₁ := by
  rw [midpoint a₂ (by linarith), midpoint a₁ h₁.ne']
  have c : cosh (a₁ / 2) < cosh (a₂ / 2) := by
    rw [cosh_lt_cosh, abs_of_pos (by linarith), abs_of_pos (by linarith)]
    linarith
  have p := cosh_pos (a₁ / 2)
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- A cut at a fixed distance from the line through the tips, or from
    the far corner, is at affine fraction c e^{-s} or c e^{-2s}. Both
    move toward the tip as the reading s grows. -/
theorem rigid_moves (c n s t : ℝ) (hc : 0 < c) (hn : 0 < n) (h : s < t) :
    c * exp (-(n * t)) < c * exp (-(n * s)) := by
  have : exp (-(n * t)) < exp (-(n * s)) := exp_lt_exp.mpr (by nlinarith)
  nlinarith

/-! ### The dilaton keeps to the affine fraction -/

/-- **The dilaton along a ray is fixed by its two end values and the
    matter at each affine fraction.** Two profiles with the same source
    and the same values at fraction 0 and fraction 1 agree everywhere. -/
theorem profile_unique (P₁ P₂ D₁ D₂ T : ℝ → ℝ)
    (h₁ : ∀ x, HasDerivAt P₁ (D₁ x) x) (k₁ : ∀ x, HasDerivAt D₁ (-T x) x)
    (h₂ : ∀ x, HasDerivAt P₂ (D₂ x) x) (k₂ : ∀ x, HasDerivAt D₂ (-T x) x)
    (e0 : P₁ 0 = P₂ 0) (e1 : P₁ 1 = P₂ 1) : ∀ x, P₁ x = P₂ x := by
  have slope : ∀ x, HasDerivAt (fun x => D₁ x - D₂ x) 0 x := by
    intro x
    simpa using (k₁ x).sub (k₂ x)
  have const := is_const_of_deriv_eq_zero (fun x => (slope x).differentiableAt)
    (fun x => (slope x).deriv)
  have line : ∀ x, HasDerivAt (fun x => P₁ x - P₂ x - (D₁ 0 - D₂ 0) * x) 0 x := by
    intro x
    have h := ((h₁ x).sub (h₂ x)).sub ((hasDerivAt_id x).const_mul (D₁ 0 - D₂ 0))
    have z : D₁ x - D₂ x - (D₁ 0 - D₂ 0) * 1 = 0 := by
      have := const x 0
      simp only at this
      linarith
    rw [z] at h
    exact h
  have flat := is_const_of_deriv_eq_zero (fun x => (line x).differentiableAt)
    (fun x => (line x).deriv)
  have at0 := flat 1 0
  simp only [mul_one, mul_zero, sub_zero] at at0
  intro x
  have atx := flat x 0
  simp only [mul_zero, sub_zero] at atx
  have c0 : D₁ 0 - D₂ 0 = 0 := by linarith
  rw [c0] at atx
  linarith

/-- Without matter the dilaton is linear in affine distance, and the
    point where it takes a given value is at one affine fraction whatever
    the length U of the ray. -/
theorem level (tip corner c U : ℝ) (hU : U ≠ 0) (hg : corner ≠ tip) :
    tip + (corner - tip) * ((c - tip) / (corner - tip) * U / U) = c := by
  have : corner - tip ≠ 0 := sub_ne_zero.mpr hg
  field_simp
  ring

/-! ### A state and a division at each reading -/

section pairs
variable {G X D α κ : Type*} [Group G] [MulAction G X] [MulAction G D]

/-- **When the state and the parts follow one rule nothing changes.** -/
theorem same_rule (I : X → D → α) (inv : ∀ (g : G) x d, I (g • x) (g • d) = I x d)
    (x₀ : X) (d₀ : D) (g : κ → G) (k : κ) : I (g k • x₀) (g k • d₀) = I x₀ d₀ :=
  inv (g k) x₀ d₀

/-- A state that is still under one rule, with parts fixed under another,
    is seen through the frame between the two rules. -/
theorem through_frame (I : X → D → α) (inv : ∀ (g : G) x d, I (g • x) (g • d) = I x d)
    (x₀ : X) (d₀ : D) (h : κ → G) (k : κ) : I x₀ (h k • d₀) = I ((h k)⁻¹ • x₀) d₀ := by
  have := inv (h k)⁻¹ x₀ (h k • d₀)
  rw [inv_smul_smul] at this
  exact this.symm

/-- **A change in a joint quantity cannot be described away.** If a
    quantity of the state and the division together differs at two
    readings, no frames at all make both the state and the division the
    same at those readings. -/
theorem moving_parts (I : X → D → α) (inv : ∀ (g : G) x d, I (g • x) (g • d) = I x d)
    (x : κ → X) (d : κ → D) (k l : κ) (ne : I (x k) (d k) ≠ I (x l) (d l)) :
    ¬ ∃ g : κ → G, g k • x k = g l • x l ∧ g k • d k = g l • d l := by
  rintro ⟨g, ex, ed⟩
  apply ne
  rw [← inv (g k) (x k) (d k), ← inv (g l) (x l) (d l), ex, ed]

end pairs

/-! ### Three sites and one state

The state is |0⟩ on the first site and (3/5)|00⟩ + (4/5)|11⟩ on the other
two. It does not change. The cut does. -/

def psi : Fin 2 → Fin 2 → Fin 2 → ℚ := fun i j k =>
  if i = 0 ∧ j = 0 ∧ k = 0 then 3 / 5 else if i = 0 ∧ j = 1 ∧ k = 1 then 4 / 5 else 0

/-- Purity of the first site, for a cut after it. -/
def purityAfterOne (f : Fin 2 → Fin 2 → Fin 2 → ℚ) : ℚ :=
  ∑ i, ∑ i', (∑ j, ∑ k, f i j k * f i' j k) ^ 2

/-- Purity of the first two sites, for a cut after them. -/
def purityAfterTwo (f : Fin 2 → Fin 2 → Fin 2 → ℚ) : ℚ :=
  ∑ i, ∑ j, ∑ i', ∑ j', (∑ k, f i j k * f i' j' k) ^ 2

/-- **One state, two cuts, two answers.** -/
theorem second_hand : purityAfterOne psi = 1 ∧ purityAfterTwo psi = 337 / 625 := by
  constructor
  · simp [purityAfterOne, psi, Fin.sum_univ_two]
    norm_num
  · simp [purityAfterTwo, psi, Fin.sum_univ_two]
    norm_num

#print axioms inner_eq
#print axioms on_surface
#print axioms from_tip
#print axioms from_near_corner
#print axioms to_axis
#print axioms axis_sinh
#print axioms to_far_corner
#print axioms width
#print axioms half
#print axioms fraction_ends
#print axioms below
#print axioms fraction_below
#print axioms midpoint
#print axioms midpoint_moves
#print axioms rigid_moves
#print axioms profile_unique
#print axioms level
#print axioms same_rule
#print axioms through_frame
#print axioms moving_parts
#print axioms second_hand
end Cut

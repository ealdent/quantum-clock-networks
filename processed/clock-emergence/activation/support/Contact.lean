import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Bounds for a stationary switch with carrier contact restricted to some clock
configurations. Complex vectors can be regarded as vectors over the reals
with the same norm. The physical identifications are given in README.md.
-/
open scoped InnerProductSpace
noncomputable section
namespace ClockContact

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Amplitude bound for two inaccessible sides and an unrestricted remainder. -/
theorem protected_sides (x y z : H) (a b c t : ℝ)
    (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) (hz : ‖z‖ ≤ c)
    (hxy : ⟪x, y⟫_ℝ ≤ a*b*t) :
    ‖x+y+z‖ ≤ Real.sqrt (a^2+b^2+2*a*b*t) + c := by
  have h : ‖x+y‖^2 ≤ a^2+b^2+2*a*b*t := by
    rw [norm_add_sq_real]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg x) hx 2,
      pow_le_pow_left₀ (norm_nonneg y) hy 2, hxy]
  have h' := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (norm_nonneg _)] at h'
  exact le_trans (norm_add_le _ _) (add_le_add h' hz)

/-- The active contribution aligns with the protected vector. -/
theorem alignment (x y : H) (a b c t : ℝ)
    (hx : ‖x‖ = a) (hy : ‖y‖ = b)
    (hxy : ⟪x, y⟫_ℝ = a*b*t) (hc : 0 ≤ c) (hn : x+y ≠ 0) :
    ‖x+y+(c/‖x+y‖) • (x+y)‖ = Real.sqrt (a^2+b^2+2*a*b*t) + c := by
  have h : ‖x+y‖^2 = a^2+b^2+2*a*b*t := by
    rw [norm_add_sq_real,hx,hy,hxy]
    ring
  have pos := norm_pos_iff.mpr hn
  rw [← h, Real.sqrt_sq pos.le]
  have eq : x+y+(c/‖x+y‖) • (x+y) = (1+c/‖x+y‖) • (x+y) := by
    rw [add_smul,one_smul]
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (add_nonneg zero_le_one
    (div_nonneg hc pos.le)),add_mul,one_mul,div_mul_cancel₀ _ pos.ne']

/-- The switch can be perfect precisely when the protected sides have
    zero product or their rotations are equivalent up to phase. -/
theorem exact_cut (a b c t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a+b+c = 1) :
    Real.sqrt (a^2+b^2+2*a*b*t) + c = 1 ↔ a=0 ∨ b=0 ∨ t=1 := by
  constructor
  · intro hroot
    by_cases h0 : a+b = 0
    · left; linarith
    have eq : Real.sqrt (a^2+b^2+2*a*b*t) = a+b := by linarith
    have pos : 0 < a+b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h0)
    have hpos := Real.sqrt_pos.mp (eq.symm ▸ pos : 0 < Real.sqrt (a^2+b^2+2*a*b*t))
    have heq := Real.sq_sqrt hpos.le
    rw [eq] at heq
    have hprod : a*b*(t-1) = 0 := by linarith
    simpa only [mul_eq_zero,sub_eq_zero,or_assoc] using hprod
  · intro cases
    have heq : a^2+b^2+2*a*b*t = (a+b)^2 := by
      rcases cases with rfl | rfl | rfl <;> ring
    rw [heq,Real.sqrt_sq (add_nonneg ha hb),h]

/-- Quantitative gap from the perfect amplitude. The quantity on the
    left is a certified lower bound without division by a small number. -/
theorem robust_gap (a b c t r f : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a+b+c = 1)
    (he : r^2 = a^2+b^2+2*a*b*t) (hf : f ≤ r+c) :
    a*b*(1-t) ≤ (a+b)*(1-f) := by
  have hs : 0 ≤ a+b := add_nonneg ha hb
  have heq : (a+b-r)*(a+b+r) = 2*(a*b*(1-t)) := by linarith
  have hk : a+b-r ≤ 1-f := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left hk hs,heq,sq_nonneg (a+b-r)]

omit [InnerProductSpace ℝ H] in
/-- Comparison with the target after an imperfect implementation. -/
theorem perturbation (x y : H) (g δ : ℝ)
    (bound : ‖x‖ ≤ g) (near : ‖y-x‖ ≤ δ) : ‖y‖ ≤ g+δ := by
  calc
    ‖y‖ = ‖x+(y-x)‖ := by rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add bound near)

/-- The untouched branch and the branch with carrier access have orthogonal
    apparatus supports. Test their superposition against ANY target unit vector.
    a is the ceiling for overlap of the untouched branch with that space. -/
theorem routed (x w z : H) (a b u v : ℝ)
    (hx : ‖x‖ = 1) (hw : ‖w‖ ≤ 1) (hz : ‖z‖ = 1)
    (orth : ⟪x,w⟫_ℝ = 0) (hcap : ⟪x,z⟫_ℝ ≤ a)
    (ha : 0 ≤ a) (hb : 0 < b) (hv : 0 ≤ v)
    (unit : a^2+b^2=1) (budget : a*v ≤ b*u) :
    ⟪u • x + v • w, z⟫_ℝ ≤ a*u+b*v := by
  have small : ‖a • x+b • w‖ ≤ 1 := by
    have sq : ‖a • x+b • w‖^2 ≤ 1 := by
      rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,orth,
        norm_smul,norm_smul,hx,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,
        abs_of_nonneg hb.le,mul_pow]
      nlinarith only [unit, pow_le_pow_left₀
        (mul_nonneg hb.le (norm_nonneg w)) (mul_le_mul_of_nonneg_left hw hb.le) 2]
    nlinarith only [sq]
  have cap : ⟪a • x+b • w, z⟫_ℝ ≤ 1 := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [hz,mul_one]
    exact small
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left] at cap ⊢
  apply le_of_mul_le_mul_left _ hb
  nlinarith only [mul_le_mul_of_nonneg_left hcap (sub_nonneg.mpr budget),
    mul_le_mul_of_nonneg_left cap hv, congrArg (fun t : ℝ => t*v) unit]

/-- When the contact probability is at most the missing weight, the
    support-line condition used in 'routed' holds. -/
theorem budget_condition (a b u v : ℝ) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (unit : a^2+b^2=1) (angles : u^2+v^2=1) (budget : v^2 ≤ b^2) :
    a*v ≤ b*u := by
  have h : (a*v)^2 ≤ (b*u)^2 := by
    rw [mul_pow,mul_pow]
    have h1 := congrArg (fun t : ℝ => t*v^2) unit
    have h2 := congrArg (fun t : ℝ => t*b^2) angles
    dsimp only at h1 h2
    linarith
  nlinarith only [h,mul_nonneg hb hu]

/-- Routed amplitude is attained by alignment along both branches. -/
theorem routed_equal (x w : H) (a b u v : ℝ)
    (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (orth : ⟪x,w⟫_ℝ = 0) :
    ⟪u • x + v • w, a • x + b • w⟫_ℝ = a*u+b*v := by
  have rev : ⟪w,x⟫_ℝ = 0 := by rw [real_inner_comm,orth]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    orth,rev,real_inner_self_eq_norm_sq,hx,hw]
  ring

/-- A missing angle leaves exactly this much probability outside the target. -/
theorem loss (a b u v : ℝ) (unit : a^2+b^2=1) (angles : u^2+v^2=1) :
    1-(a*u+b*v)^2 = (b*u-a*v)^2 := by
  have h : (a^2+b^2)*(u^2+v^2) = 1 := by rw [unit,angles,one_mul]
  linarith

/-- In the two settings of an inaccessible binary control the untransported
    remote amplitude is the same vector w. The two desired corrections are
    r and s. Their average overlap is limited by their midpoint length. -/
theorem midpoint (r s w : H) (a b t : ℝ) (hw : ‖w‖ ≤ b)
    (hm : ‖r+s‖ ≤ 2*a*t) :
    ⟪r,w⟫_ℝ + ⟪s,w⟫_ℝ ≤ 2*(a*b*t) := by
  rw [← inner_add_left]
  calc
    _ ≤ ‖r+s‖ * ‖w‖ := real_inner_le_norm _ _
    _ ≤ 2*a*t*b := mul_le_mul hm hw (norm_nonneg w) ((norm_nonneg _).trans hm)
    _ = _ := by ring

/-- A hidden switch forces a bounded membership amplitude in at least one
    of its two settings. The remaining positions may even adapt to the setting. -/
theorem unread (x y₀ y₁ z₀ z₁ : H) (a b c t : ℝ)
    (hx : ‖x‖ ≤ a) (hy₀ : ‖y₀‖ ≤ b) (hy₁ : ‖y₁‖ ≤ b)
    (hz₀ : ‖z₀‖ ≤ c) (hz₁ : ‖z₁‖ ≤ c)
    (mean : ⟪x,y₀⟫_ℝ + ⟪x,y₁⟫_ℝ ≤ 2*(a*b*t)) :
    min ‖x+y₀+z₀‖ ‖x+y₁+z₁‖ ≤ Real.sqrt (a^2+b^2+2*a*b*t) + c := by
  by_cases h : ⟪x,y₀⟫_ℝ ≤ a*b*t
  · exact (min_le_left _ _).trans (protected_sides x y₀ z₀ a b c t hx hy₀ hz₀ h)
  · exact (min_le_right _ _).trans (protected_sides x y₁ z₁ a b c t hx hy₁ hz₁ (by linarith))

/-- The square around one switch is flat precisely when both endpoint
    corrections fit the relative transport. -/
theorem through_edge {G : Type*} [Group G] (u f w : G) :
    w*f = f*u ↔ w = f*u*f⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]

/-- The two settings require the same physical correction precisely when
    the local rotation commutes with the incoming correction. -/
theorem invisible {G : Type*} [Group G] (u f : G) :
    f*u*f⁻¹ = u ↔ f*u = u*f := by
  rw [eq_comm, ← through_edge, eq_comm]

/-- A midpoint of conjugate corrections is fixed by that conjugation
    when f has square minus identity. This makes the hidden-control bound sharp. -/
theorem fixed_midpoint {R : Type*} [Ring R] (u f : R) (h : f*f = -1) :
    f*(u - f*u*f) = (u - f*u*f)*f := by
  rw [mul_sub,sub_mul,← mul_assoc,← mul_assoc,h,mul_assoc (f*u) f f,h]
  simp only [one_mul,neg_mul,mul_neg_one,sub_neg_eq_add,add_comm]

#print axioms midpoint
#print axioms unread
#print axioms through_edge
#print axioms invisible
#print axioms fixed_midpoint
#print axioms protected_sides
#print axioms alignment
#print axioms exact_cut
#print axioms robust_gap
#print axioms perturbation
#print axioms routed
#print axioms budget_condition
#print axioms routed_equal
#print axioms loss
end ClockContact

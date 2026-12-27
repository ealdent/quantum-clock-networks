import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open Set
namespace JTTurns

/-- l,w are positive signed normal derivatives. q is pressure/density.
    Use the extrinsic curvature form of the junction even at a turn. -/
theorem force (r a l w q : ℝ) (hl : 0 < l) (hw : 0 < w) (h : w < l)
    (eq : r * ((a+r)/l - (a+r)/w) = -q*(l-w)) :
    r*a+r^2 = q*l*w := by
  field_simp at eq
  apply mul_right_cancel₀ (sub_ne_zero.mpr h.ne)
  linarith

theorem curvature (m b r a v l w q : ℝ)
    (hl : l^2 = v^2+r^2-m) (hw : w^2 = v^2+r^2-b)
    (eq : r*a+r^2 = q*l*w) :
    2*v^2-r*a = v^2+(b+m)/2+(l-w)^2/2+(1-q)*l*w := by
  linarith

/-- Sign and quantitative lower bound for the numerator of (1/r)''. -/
theorem convex (m b r a v l w q : ℝ) (den : 0 < w) (hh : w < l)
    (cap : q ≤ 1) (mass : 0 ≤ b+m)
    (eq : 2*v^2-r*a = v^2+(b+m)/2+(l-w)^2/2+(1-q)*l*w) :
    0 < 2*v^2-r*a ∧ v^2+(b+m)/2+(l-w)^2/2 ≤ 2*v^2-r*a ∧
    r*a < v^2 := by
  have h1 := sq_pos_of_pos (sub_pos.mpr hh)
  have h2 := mul_nonneg (mul_nonneg (sub_nonneg.mpr cap) (den.trans hh).le) den.le
  exact ⟨by linarith [sq_nonneg v],by linarith,by linarith⟩

/-- Convexity stays quantitative even when b+m=0. -/
theorem uniform (m b r R v l w : ℝ) (hm : 0 ≤ b+m)
    (hr : 0 ≤ r) (hR : r ≤ R)
    (hl : l^2 = v^2+r^2-m) (hw : w^2 = v^2+r^2-b) :
    min 1 ((b-m)^2/(8*(1+R^2))) ≤ v^2+(l-w)^2/2 := by
  by_cases hv : 1 ≤ v^2
  · exact (min_le_left _ _).trans (by linarith [sq_nonneg (l-w)])
  have h : (l+w)^2 ≤ 4*(1+R^2) := by nlinarith [sq_nonneg (l-w)]
  have hd : b-m = (l+w)*(l-w) := by linarith
  apply (min_le_right _ _).trans
  apply le_trans (b:=(l-w)^2/2) _ (by linarith [sq_nonneg v])
  rw [div_le_iff₀ (by positivity),hd,mul_pow]
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg (l-w))]

theorem reciprocal (r v : ℝ → ℝ) (s a : ℝ) (hr : 0 < r s)
    (h : HasDerivAt r (v s) s) (k : HasDerivAt v a s) :
    HasDerivAt (fun t => (r t)⁻¹) (-v s/(r s)^2) s ∧
    HasDerivAt (fun t => -v t/(r t)^2) ((2*(v s)^2-r s*a)/(r s)^3) s := by
  constructor
  · convert h.inv hr.ne' using 1
  · convert k.neg.div (h.pow 2) (pow_ne_zero _ hr.ne') using 1
    simp only [Pi.pow_apply,Pi.neg_apply]
    field_simp
    ring

theorem uniqueTurn (g f : ℝ → ℝ) (x y : ℝ) (xy : x < y)
    (hd : ∀ s ∈ Icc x y, HasDerivAt g (f s) s)
    (pos : ∀ s ∈ Ioo x y, 0 < f s) (hx : g x = 0) : 0 < g y := by
  have hc : ContinuousOn g (Icc x y) := fun s hs => (hd s hs).continuousAt.continuousWithinAt
  obtain ⟨s,hs,h⟩ := exists_hasDerivAt_eq_slope g f xy hc
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have z := pos s hs
  rw [h,hx,sub_zero] at z
  exact (div_pos_iff_of_pos_right (sub_pos.mpr xy)).mp z

/-- On a bounded exterior band the midpoint deficit limits total proper
    length, without forbidding a single isolated maximum radius. -/
theorem duration (z v a : ℝ → ℝ) (x y k M : ℝ) (hxy : x ≤ y)
    (dz : ∀ s ∈ Icc x y, HasDerivAt z (v s) s)
    (dv : ∀ s ∈ Icc x y, HasDerivAt v (a s) s)
    (cap : ∀ s ∈ Icc x y, k ≤ a s)
    (hz : 0 ≤ z (x/2+y/2)) (hx : z x ≤ M) (hy : z y ≤ M) :
    k*(y-x)^2 ≤ 8*M := by
  let g := fun t => z t - k*t^2/2
  let d := fun t => v t - k*t
  have hg (t : ℝ) (ht : t ∈ Icc x y) : HasDerivAt g (d t) t := by
    convert (dz t ht).sub ((((hasDerivAt_id' t).pow 2).const_mul k).div_const 2) using 1
    unfold d
    ring
  have hc : ConvexOn ℝ (Icc x y) g := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (f':=d) (f'':=fun t => a t-k)
      (convex_Icc x y)
    · exact fun s hs => (hg s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hg s (interior_subset hs)).hasDerivWithinAt
    · intro s hs
      exact ((dv s (interior_subset hs)).sub
        (by simpa using (hasDerivAt_id' s).const_mul k :
          HasDerivAt (fun t => k*t) k s)).hasDerivWithinAt
    · exact fun s hs => sub_nonneg.mpr (cap _ (interior_subset hs))
  have j := hc.2 (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul, g] at j
  rw [show (1:ℝ)/2*x+1/2*y=x/2+y/2 by ring] at j
  linarith

/-- Static or minimum-radius possibility needs negative mean mass.
    Squared rest threshold. -/
theorem threshold (m b r a l w q : ℝ) (hr : 0 < r) (ha : 0 ≤ a)
    (hl : l^2=r^2-m) (hw : w^2=r^2-b) (lp : 0 < l) (wp : 0 < w)
    (h : r*a+r^2=q*l*w) (cap : q ≤ 1) :
    (m+b)*r^2 ≤ m*b := by
  have h1 : r^2 ≤ l*w := by
    nlinarith [mul_nonneg (sub_nonneg.mpr cap) (mul_pos lp wp).le]
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  rw [mul_pow, hl, hw] at h2
  linarith

#print axioms force
#print axioms curvature
#print axioms convex
#print axioms uniform
#print axioms reciprocal
#print axioms uniqueTurn
#print axioms duration
#print axioms threshold
end JTTurns

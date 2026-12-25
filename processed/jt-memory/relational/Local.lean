import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Fixed metric patch with an independent marker and gravitating matter.
   Coordinates x,y are null labels. N=(1+xy)Φ. -/
noncomputable section
namespace LocalJT
open Set

/-- The curl of each of the three source one-forms vanishes by stress
    conservation. Variables ay, bx, hx, hy are the indicated partials of
    A=Txx, B=Tyy, H=Txy. -/
theorem integrable (x y H ay bx hx hy : ℝ)
    (hd : 0 < 1+x*y)
    (h₁ : (1+x*y)*(ay+hx) + 2*y*H=0)
    (h₂ : (1+x*y)*(bx+hy) + 2*x*H=0) :
    x*ay-H-y*hy = y*bx-H-x*hx ∧
    -ay-2*y*H-y^2*hy = hx+y^2*bx ∧
    hy+x^2*ay = -bx-2*x*H-x^2*hx := by
  refine ⟨?_, ?_, ?_⟩
  · apply mul_left_cancel₀ hd.ne'
    linarith only [congrArg (x * ·) h₁, congrArg (y * ·) h₂]
  · apply mul_left_cancel₀ hd.ne'
    linarith only [h₁, congrArg (y^2 * ·) h₂]
  · apply mul_left_cancel₀ hd.ne'
    linarith only [h₂, congrArg (x^2 * ·) h₁]

/-- Differentiating N=a(1-xy)+bx+cy with the reconstructed gradients. -/
theorem gradient (x y A B H a b c : ℝ) :
    (x*A-y*H)*(1-x*y)-a*y + x*(-A-y^2*H)+b + y*(H+x^2*A) = b-y*a ∧
    (y*B-x*H)*(1-x*y)-a*x + x*(H+y^2*B) + y*(-B-x^2*H)+c = c-x*a := by
  constructor <;> ring

/-- The three JT equations in the unscaled numerator variable. -/
theorem equations (x y A B H a b c : ℝ) :
    (-A-y^2*H) - y*(x*A-y*H) = -(1+x*y)*A ∧
    (-B-x^2*H) - x*(y*B-x*H) = -(1+x*y)*B ∧
    (1+x*y)*((H+y^2*B) - a - y*(y*B-x*H)) -
      x*(b-y*a)-y*(c-x*a)+(a*(1-x*y)+b*x+c*y) = (1+x*y)^2*H := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Independent shifts of the three integration constants can compensate
    arbitrary shifts of the first three corners, but not four independent ones. -/
theorem corners (a b c : ℝ) :
    a+(b-a)=b ∧ a+(c-a)=c ∧ (b-a)+(c-a) = b+c-2*a := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Material operators commute with a disjoint marker projection
    under an arbitrary material automorphism, including internal interactions. -/
theorem passive {R : Type*} [Ring R] (W Z E : R)
    (z : Z*Z=1) (fix : Z*W=W*Z) (e : Z*E=E*Z)
    (V : R) (inv : V*W=1) (inv' : W*V=1) :
    Z*(V*E*W)*Z = V*E*W := by
  have v : Z*V = V*Z := by
    calc
      _ = (V*W)*(Z*V) := by rw [inv, one_mul]
      _ = V*(W*Z)*V := by simp only [mul_assoc]
      _ = V*Z := by rw [← fix]; simp only [mul_assoc, inv', mul_one]
  calc
    _ = (Z*V)*E*W*Z := by simp only [mul_assoc]
    _ = V*(Z*E)*W*Z := by rw [v]; simp only [mul_assoc]
    _ = V*E*(Z*W)*Z := by rw [e]; simp only [mul_assoc]
    _ = V*E*W := by rw [fix]; simp only [mul_assoc, z, mul_one]

/-- A normalized null pulse at s and the baseline of χ=x−1/4+m.
    F is (1+z²)(Φ−9/4) along x=y=z. -/
def K (s z : ℝ) := max 0 ((z-s)*(1+s*z))
def F (s z : ℝ) := -5/4+(13/2-s)*z-15/4*z^2-z^4/6-K s z

theorem endpoint (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) :
    F s 1 = 1/12+(s-1/2)^2 := by
  have h₀ : 0 ≤ (1-s)*(1+s*1) :=
    mul_nonneg (sub_nonneg.mpr h.2) (by linarith [h.1])
  unfold F K
  rw [max_eq_right h₀]
  ring

theorem mirror (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) :
    F s 1=F (1-s) 1 := by
  rw [endpoint s h, endpoint (1-s) ⟨by linarith [h.2],by linarith [h.1]⟩]
  ring

theorem kernel_chord (s z r : ℝ) (hs : 0 ≤ s) (hr : z ≤ r)
    (hu : r ≤ 1) :
    (1-z)*K s r ≤ (1-r)*K s z + (r-z)*K s 1 := by
  have low : 0 ≤ 1-r := sub_nonneg.mpr hu
  have mid : 0 ≤ r-z := sub_nonneg.mpr hr
  have pos : 0 ≤ 1-z := by linarith
  unfold K
  rw [mul_max_of_nonneg _ _ pos, mul_zero]
  refine max_le (add_nonneg (mul_nonneg low (le_max_left _ _))
    (mul_nonneg mid (le_max_left _ _))) ?_
  have eq : (1-z)*((r-s)*(1+s*r)) + s*(1-z)*(1-r)*(r-z) =
      (1-r)*((z-s)*(1+s*z))+(r-z)*((1-s)*(1+s*1)) := by ring
  exact (le_add_of_nonneg_right (by positivity)).trans (eq.le.trans
    (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) low)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) mid)))

theorem chord (s z r : ℝ) (hs : 0 ≤ s) (hz : 0 ≤ z) (hr : z ≤ r)
    (hu : r ≤ 1) :
    (1-r)*F s z + (r-z)*F s 1 ≤ (1-z)*F s r := by
  have low : 0 ≤ 1-r := sub_nonneg.mpr hu
  have mid : 0 ≤ r-z := sub_nonneg.mpr hr
  have pos : 0 ≤ 1-z := by linarith
  have pr : 0 ≤ r := hz.trans hr
  have g : 0 ≤ (1-z)*(1-r)*(r-z)*(15/4+(z^2+z*r+r^2+z+r+1)/6) := by
    positivity
  unfold F
  linarith only [g, kernel_chord s z r hs hr hu]

def ConcaveToEnd (f : ℝ → ℝ) : Prop :=
  ∀ z r : ℝ, 0 ≤ z → z ≤ r → r ≤ 1 →
    (1-r)*f z + (r-z)*f 1 ≤ (1-z)*f r

/-- Works for the averaged smooth pulse, via linearity of the chord bound. -/
theorem up (f : ℝ → ℝ) (h : ConcaveToEnd f) (endpos : 0 < f 1)
    (z r : ℝ) (hz : 0 ≤ z) (hr : z < r) (hu : r ≤ 1)
    (nonneg : 0 ≤ f z) : 0 < f r := by
  have bound := h z r hz hr.le hu
  have pos := mul_pos (sub_pos.mpr hr) endpos
  have low := mul_nonneg (sub_nonneg.mpr hu) nonneg
  by_contra! fail
  linarith only [bound, pos, low, mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 1-z by linarith) fail]

theorem crossing (f : ℝ → ℝ) (h : ConcaveToEnd f) (endpos : 0 < f 1)
    (start : f 0 < 0) (cont : ContinuousOn f (Icc 0 1)) :
    ∃! z : ℝ, z ∈ Icc (0:ℝ) 1 ∧ f z=0 := by
  obtain ⟨z,hz,hf⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) cont
    (show (0:ℝ) ∈ Icc (f 0) (f 1) from ⟨start.le,endpos.le⟩)
  refine ⟨z, ⟨hz,hf⟩, ?_⟩
  rintro r ⟨hr,hg⟩
  rcases lt_trichotomy r z with h₁|h₁|h₁
  · exact False.elim (hf.le.not_gt (up f h endpos r z hr.1 h₁ hz.2 hg.ge))
  · exact h₁
  · exact False.elim (hg.le.not_gt (up f h endpos z r hz.1 h₁ hr.2 hf.ge))

theorem single (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) :
    ∃! z : ℝ, z ∈ Icc (0:ℝ) 1 ∧ F s z=0 := by
  refine crossing _ (chord s · · h.1) ?_ ?_ ?_
  · rw [endpoint s h]
    positivity
  · unfold F K
    rw [max_eq_left (by linarith [h.1])]
    norm_num
  · apply Continuous.continuousOn
    unfold F K
    apply Continuous.sub
    · continuity
    · exact continuous_const.max (by continuity)

/-- Three equal moments imply an identical dilaton jet outside the
    pulse band. The two source laws use equal-profile translates. -/
def kernel (s x y : ℝ) := (x-s)*(1+s*y)

theorem outside (t x y : ℝ) :
    (1/8+t)+3*(5/8+t)=3*(3/8+t)+(7/8+t) ∧
    (1/8+t)^2+3*(5/8+t)^2=3*(3/8+t)^2+(7/8+t)^2 ∧
    kernel (1/8+t) x y + 3*kernel (5/8+t) x y =
    3*kernel (3/8+t) x y + kernel (7/8+t) x y := by
  unfold kernel
  refine ⟨?_,?_,?_⟩ <;> ring

def base (z : ℝ) := -5/4+6*z-15/4*z^2-z^4/6

/-- All quoted bounds survive a common smooth spread by 1/256. -/
theorem brackets :
    0 < base (127/512) ∧ base (129/512) - (129/512-33/256)/4 < 0 ∧
    0 < base (1/2)-1/2 := by
  unfold base
  norm_num

theorem boundL (s : ℝ) (h : 3/8-1/256 ≤ s) :
    K s (127/512) = 0 := by
  have a : 127/512 - s ≤ 0 := by linarith
  have b : 0 ≤ 1+s*(127/512) := by linarith
  exact max_eq_left (mul_nonpos_of_nonpos_of_nonneg a b)

theorem boundR (s : ℝ) (h : s ∈ Icc (0:ℝ) (33/256)) :
    129/512 - 33/256 ≤ K s (129/512) := by
  have a : 0 ≤ 129/512 - s := by linarith [h.2]
  have b : 0 ≤ s*(129/512) := by linarith [h.1]
  exact le_max_of_le_right (by linarith [mul_nonneg a b,h.2])

theorem half (s : ℝ) (h : 0 ≤ s) : K s (1/2) ≤ 1/2 := by
  unfold K
  exact max_le (by norm_num) (by nlinarith)

theorem sign_test (f g : ℝ → ℝ) (hf : ConcaveToEnd f) (hg : ConcaveToEnd g)
    (f1 : 0 < f 1) (g1 : 0 < g 1)
    (fl : 0 < f (127/512)) (gr : g (129/512) < 0)
    (x y m n : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (fx : f x=0) (gy : g y=0) (hm : m ≤ 1/512) (hn : -(1/512) ≤ n) :
    x-1/4+m < 0 ∧ 0 < y-1/4+n := by
  have left : x < 127/512 := by
    by_contra! rev
    rcases rev.eq_or_lt with eq|lt
    · rw [← eq] at fx; linarith
    · linarith [up f hf f1 _ _ (by norm_num) lt hx.2 fl.le]
  have right : 129/512 < y := by
    by_contra! rev
    rcases rev.eq_or_lt with eq|lt
    · rw [eq] at gy; linarith
    · linarith [up g hg g1 _ _ hy.1 lt (by norm_num) gy.ge]
  constructor <;> linarith

#print axioms integrable
#print axioms gradient
#print axioms equations
#print axioms corners
#print axioms passive
#print axioms endpoint
#print axioms mirror
#print axioms kernel_chord
#print axioms chord
#print axioms up
#print axioms crossing
#print axioms single
#print axioms outside
#print axioms brackets
#print axioms boundL
#print axioms boundR
#print axioms half
#print axioms sign_test
end LocalJT

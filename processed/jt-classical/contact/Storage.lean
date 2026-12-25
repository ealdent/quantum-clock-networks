import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Real Set
namespace Storage

section Operators
variable {A : Type*} [Ring A]

/-- Any spectral function restricted to a two-dimensional record pair
    is a linear combination of that pair's two spectral projections.
    This is also valid sector by sector with spectators. -/
theorem locked (p a b : A) (ha : a*p=p*a) (hb : b*p=p*b) :
    (a*p+b*(1-p))*p = p*(a*p+b*(1-p)) := by
  rw [add_mul,mul_add p,← mul_assoc p a,← mul_assoc p b,← ha,← hb]
  noncomm_ring

/-- History of a repeatable sign, including spectator phases. -/
theorem history (p u v : A) (hu : u*p=p*u) (hv : v*p=p*v)
    (hp : p*p=p) :
    p*v*p*u*p=v*u*p ∧ (1-p)*v*p*u*p=0 := by
  have t : p*v*p*u*p=v*u*p := by
    calc
      _ = v*(p*p)*u*p := by rw [← hv]; noncomm_ring
      _ = v*u*p := by rw [hp, mul_assoc v p u, ← hu, mul_assoc, mul_assoc, hp, mul_assoc]
  refine ⟨t,?_⟩
  calc
    _ = v*p*u*p-p*v*p*u*p := by noncomm_ring
    _ = 0 := by rw [t, mul_assoc v p u, ← hu, mul_assoc, mul_assoc, hp, mul_assoc, sub_self]

/-- Even an unlimited number of unattended, diagonal queries leaves
    the later report unchanged. One induction step in the dual picture. -/
theorem passive (q p : A) (hp : p*p=p) (hq : p*q=q*p) :
    p*q*p + (1-p)*q*(1-p) = q := by
  rw [hq,mul_assoc,hp]
  have z : (1-p)*q=q*(1-p) := by rw [sub_mul,one_mul,hq,mul_sub,mul_one]
  rw [z,mul_assoc,show (1-p)*(1-p)=1-p by rw [sub_mul,one_mul,mul_sub,mul_one,hp]; abel]
  noncomm_ring
end Operators

def mean (x y : ℝ) := (3/10)*(cos x-cos y)
def residual (x y : ℝ) := (3/10)*(sin x-sin y)

theorem mirror (x y : ℝ) :
    mean (-x) (-y) = mean x y ∧
    (residual x y + residual (-x) (-y))/2=0 := by
  simp only [mean,residual,cos_neg,sin_neg]
  exact ⟨trivial,by ring⟩

theorem normalized (x y : ℝ) (hx : |x| ≤ 0.036) (hy : |y-π| ≤ 0.068) :
    0.64977 < 1/2 + mean x y/4 ∧ |residual x y| ≤ 0.0312 := by
  have a := sq_le_sq.mpr (hx.trans (le_abs_self _))
  have b := sq_le_sq.mpr (hy.trans (le_abs_self _))
  have h := Real.one_sub_sq_div_two_le_cos (x:=y-π)
  rw [cos_sub_pi] at h
  have i := (abs_sin_le_abs (x:=y-π)).trans hy
  rw [sin_sub_pi,abs_neg] at i
  have j := (abs_sin_le_abs (x:=x)).trans hx
  unfold mean residual
  constructor
  · linarith [Real.one_sub_sq_div_two_le_cos (x:=x)]
  · rw [abs_le]; constructor <;> linarith [abs_le.mp i,abs_le.mp j]

/-- Bound on projected mean supplied by the equal-block disk bound.
    There is no purity or marginal restriction on the null state. -/
theorem projected (x y n : ℝ) (hx : |x| ≤ 0.036) (hy : |y-π| ≤ 0.068)
    (h : |n| ≤ |(x-(y-π))/2|) :
    0.63677 < 1/2+(mean x y-n)/4 := by
  have k := (le_abs_self _).trans h
  have v : |(x-(y-π))/2| ≤ 0.052 := by
    rw [abs_le]; constructor <;> linarith [abs_le.mp hx,abs_le.mp hy]
  linarith [(normalized x y hx hy).1]

/-- A full-rank source can produce an exactly diagonal marginal without
    a symmetry flag. The input hypotheses bracket the device parameter. -/
theorem resonance (x : ℝ) (f : ℝ → ℝ) (hx : |x| ≤ 0.036)
    (hf : ContinuousOn f (Icc 0.056 0.061))
    (lo : x + f 0.056 < π) (hi : π < x + f 0.061) :
    ∃ d ∈ Icc (0.056:ℝ) 0.061, residual x (f d)=0 ∧
      0.6499 < 1/2+mean x (f d)/4 := by
  obtain ⟨d,hd,he⟩ := intermediate_value_Icc (by norm_num : (0.056:ℝ) ≤ 0.061)
    hf (show π-x ∈ Icc (f 0.056) (f 0.061) from ⟨by linarith,by linarith⟩)
  refine ⟨d,hd,?_⟩
  unfold residual mean
  rw [he,sin_pi_sub,cos_pi_sub]
  have a := sq_le_sq.mpr (hx.trans (le_abs_self _))
  exact ⟨by ring,by linarith [Real.one_sub_sq_div_two_le_cos (x:=x)]⟩

/-- Splitting is irrelevant to populations even when the stable level
    phase has no limit. This checks the two diagonal matrix entries. -/
theorem populations (a b x y : ℂ) (hx : star x*x=1) (hy : star y*y=1) :
    x*a*star x=a ∧ y*b*star y=b := by
  constructor
  · calc
      _ = (star x*x)*a := by ring
      _ = a := by rw [hx,one_mul]
  · calc
      _ = (star y*y)*b := by ring
      _ = b := by rw [hy,one_mul]

#print axioms locked
#print axioms history
#print axioms passive
#print axioms mirror
#print axioms normalized
#print axioms projected
#print axioms resonance
#print axioms populations
end Storage

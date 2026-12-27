import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/- h=log(r/R) is the integrated strain. A static radial transfer in
   the two signs of the axial coupling. No initial meter polarization. -/
noncomputable section
open Set Real
namespace Strain

theorem kinematics (n r u : ℝ) (hn : 0 < n) (hr : 0 < r) :
    n*r*(1/r)*(u/(n*r))=u/r := by field_simp

theorem pressure (d x z : ℝ) (hd : 0 < d) (hu : d ≤ 0.00000001)
    (hx : |x| ≤ 1) (hz : |z| ≤ 1) :
    let j := 0.02+d*(z-3)
    let p := 0.02+d*(2*z-6-x)
    0<p ∧ p<j ∧ 0.019<j ∧ j≤0.02 := by
  obtain ⟨x1,x2⟩ := abs_le.mp hx
  obtain ⟨z1,z2⟩ := abs_le.mp hz
  have a := mul_le_mul_of_nonneg_left x1 hd.le
  have b := mul_le_mul_of_nonneg_left x2 hd.le
  have c := mul_le_mul_of_nonneg_left z1 hd.le
  have e := mul_le_mul_of_nonneg_left z2 hd.le
  dsimp
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem admissible (u j : ℝ) (pu : 0 ≤ u) (hu : u ≤ 0.01)
    (jl : 0.019 < j) (ju : j ≤ 0.02) :
    j^2*u^2<0.144 ∧
    1 ≤ 0.144^2/(4*j^2)-1+0.088*u^2+j^2/4*u^4 := by
  have a : j^2 ≤ 0.02^2 := by nlinarith
  have b : u^2 ≤ 0.01^2 := by nlinarith
  have c := mul_le_mul a b (sq_nonneg _) (by positivity)
  have pj : 0 < j := by linarith
  have e : 2 ≤ 0.144^2/(4*j^2) := by rw [le_div_iff₀ (by positivity)]; linarith
  exact ⟨by linarith,by nlinarith [show 0 ≤ j^2/4*u^4 by positivity]⟩

/-- The transverse component after flipping the connection is unchanged,
    the population changes sign. Conditional averaging over marker sign. -/
theorem parity (t c x z : ℝ) :
    (c*x + (-c)*x)/2=0 ∧
    (c*z + (-c)*(-z))/2=c*z ∧
    ((1+t)*c*z+(1-t)*c*(-z))/2=t*c*z := by
  exact ⟨by ring,by ring,by ring⟩

theorem score (z : ℝ) (hz : 0.9999 ≤ z) :
    0.64998 < 1/2+0.6*z/4 ∧ 0.58999 < 1/2+0.6*0.6*z/4 := by
  constructor <;> linarith

def corr (x z : ℝ → ℝ) (h : ℝ) :=
    x h*cos h + z h*sin h - 0.0001*exp (-2*h)

theorem growth (x z e : ℝ → ℝ) (h : ℝ)
    (dx : HasDerivAt x (-z h + e h) h)
    (dz : HasDerivAt z (x h) h) :
    HasDerivAt (corr x z) (e h*cos h+0.0002*exp (-2*h)) h := by
  have a : HasDerivAt (fun t : ℝ => -2*t) (-2) h := by
    simpa using (hasDerivAt_id' h).const_mul (-2:ℝ)
  have b := ((dx.mul (hasDerivAt_cos h)).add (dz.mul (hasDerivAt_sin h))).sub
    (a.exp.const_mul 0.0001)
  convert b using 1
  ring

/-- Perturbative result *throughout the infinite branch*, not just
    the first winding. e accounts for the gravity term in dx/dh. -/
theorem envelope (x z e : ℝ → ℝ)
    (dx : ∀ h, 0 ≤ h → HasDerivAt x (-z h + e h) h)
    (dz : ∀ h, 0 ≤ h → HasDerivAt z (x h) h)
    (small : ∀ h, 0 ≤ h → |e h| ≤ 0.0002*exp (-2*h))
    (base : x 0 = 1) (h : ℝ) (hh : 0 ≤ h) :
    0.9999 ≤ x h*cos h + z h*sin h := by
  have localD (t : ℝ) (ht : t ∈ Ici 0) := growth x z e t (dx t ht) (dz t ht)
  have mono : MonotoneOn (corr x z) (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (f':=fun t => e t*cos t+0.0002*exp (-2*t))
    · exact fun t ht => (localD t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (localD t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      have ub := small t (interior_subset ht : t ∈ Ici (0:ℝ))
      have k : |e t*cos t| ≤ |e t| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
      linarith [neg_le_abs (e t*cos t)]
  have q := mono (left_mem_Ici) hh hh
  simp [corr,base] at q
  linarith [exp_pos (-(2*h))]

/-- Infinitely many alternating exact equality sections and ≥99.99%
    peaks. The inequalities refer to a single continuous solution. -/
theorem windings (x z : ℝ → ℝ)
    (hc : ContinuousOn z (Ici 0))
    (h : ∀ t, 0 ≤ t → 0.9999 ≤ x t*cos t + z t*sin t)
    (n : ℕ) :
    let b := ((n+1:ℕ):ℝ)*(2*π)
    0.9999 ≤ z (π/2+b) ∧
    ∃ a ∈ Ioo (-(π/2)+b) (π/2+b), z a = 0 := by
  dsimp only
  have bo : 0 ≤ -(π/2)+((n+1:ℕ):ℝ)*(2*π) := by
    push_cast
    nlinarith [pi_pos]
  have o : -(π/2)+((n+1:ℕ):ℝ)*(2*π) < π/2+((n+1:ℕ):ℝ)*(2*π) :=
    by linarith [pi_pos]
  have lo := h _ bo
  have hi := h _ (bo.trans o.le)
  rw [sin_add_nat_mul_two_pi,cos_add_nat_mul_two_pi,cos_neg,sin_neg,
    cos_pi_div_two,sin_pi_div_two,mul_zero,zero_add] at lo
  rw [sin_add_nat_mul_two_pi,cos_add_nat_mul_two_pi,cos_pi_div_two,
    sin_pi_div_two,mul_zero,zero_add,mul_one] at hi
  refine ⟨hi,?_⟩
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc o.le
    (hc.mono (fun r hr => (bo.trans hr.1 : 0 ≤ r)))
    (show (0:ℝ) ∈ Icc _ _ from ⟨by linarith [lo],by linarith [hi]⟩)
  refine ⟨a,⟨?_,?_⟩,he⟩
  · exact lt_of_le_of_ne ha.1 (fun eq => by rw [← eq] at he; linarith)
  · exact lt_of_le_of_ne ha.2 (fun eq => by rw [eq] at he; linarith)

#print axioms kinematics
#print axioms pressure
#print axioms admissible
#print axioms parity
#print axioms score
#print axioms growth
#print axioms envelope
#print axioms windings
end Strain

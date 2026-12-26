import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace PathCount
open Real Set Finset

-- This controls the squared displacement caused by clipping large eigenvalues.
theorem clip_log (y : ℝ) (hy : 0 < y) (hi : y ≤ 1) :
    2*(1-y)^2 ≤ -log y := by
  let f := fun x : ℝ => log x + 2*(1-x)^2
  have diff (x : ℝ) (hx : 0 < x) : HasDerivAt f ((1-2*x)^2/x) x := by
    have a := (hasDerivAt_id' x).const_sub (1:ℝ)
    convert (hasDerivAt_log hx.ne').add ((a.pow 2).const_mul 2) using 1
    field_simp
    ring
  have m := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi (0:ℝ))
    (f := f) (f' := fun x => (1-2*x)^2/x)
    (fun x hx => (diff x hx).continuousAt.continuousWithinAt)
    (fun x hx => (diff x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => div_nonneg (sq_nonneg _) (le_of_lt (show 0 < x from interior_subset hx)))
  have z := m (show y ∈ Set.Ioi (0:ℝ) from hy) (show (1:ℝ) ∈ Set.Ioi (0:ℝ) from (zero_lt_one : (0:ℝ) < 1)) hi
  dsimp [f] at z
  rw [log_one] at z
  linarith

-- The integrated loss estimate after weighted Cauchy-Schwarz.
theorem pressure (D b L R : ℝ) (hR : 101*R ≤ 100)
    (loss : (1-R)^2 ≤ 12*D) (spectral : 4*D ≤ b*L) :
    (1:ℝ) ≤ 31000*b*L := by
  have a : 0 ≤ 100-101*R := by linarith
  have z : (1:ℝ) ≤ 10201*(1-R)^2 := by nlinarith [sq_nonneg (100-101*R)]
  linarith

theorem count_bound (V m a b L W : ℝ)
    (ha : 0 < a) (hL : 0 < L) (hm : 0 ≤ m)
    (variance : V ≤ 50) (flux : V = 2*m*b^2/a)
    (point : a*W ≤ 1) (ratio : 5*L ≤ 8*W)
    (pressure_lb : 1 ≤ 31000*b*L) :
    m ≤ 40000000000*L := by
  have fa : 2*m*b^2 ≤ 50*a := by
    rw [flux] at variance
    exact (div_le_iff₀ ha).mp variance
  have f : a*L ≤ 8/5 := by
    nlinarith [mul_le_mul_of_nonneg_left ratio ha.le]
  have r : 1 ≤ 31000^2*b^2*L^2 := by
    nlinarith [sq_nonneg (31000*b*L-1)]
  have r' := mul_le_mul_of_nonneg_left r hm
  have z := mul_le_mul_of_nonneg_right fa (sq_nonneg L)
  have y := mul_le_mul_of_nonneg_right f hL.le
  nlinarith

-- Matrix-entry consequences of the discrete harmonic oscillator action.
theorem edge_energy (p q c s : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    c/s/p*p + c/s/q*q - 2/(s*Real.sqrt p*Real.sqrt q) *
      (Real.sqrt p*Real.sqrt q*c) = 0 := by
  have ap := Real.sqrt_pos.mpr hp
  have aq := Real.sqrt_pos.mpr hq
  field_simp
  ring

end PathCount
#print axioms PathCount.clip_log
#print axioms PathCount.pressure
#print axioms PathCount.count_bound
#print axioms PathCount.edge_energy

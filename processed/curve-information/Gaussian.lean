import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace GaussianInformation
open Real Set

/-- Coordinate form of the oscillator energy inequality after whitening.
    v is the momentum second moment, w the oscillator frequency. -/
theorem oscillator (w v a : ℝ) (hw : 0 < w) (scale : a = 4*w^2)
    (budget : v ≤ a/4) :
    (w + v/w - 1)/2 ≤ (2*w-1)/2 := by
  have b : v/w ≤ w := (div_le_iff₀ hw).mpr (by nlinarith)
  linarith

def g (x : ℝ) := (x+1) * log (x+1) - x * log x

/-- Thermal cross entropy at any smaller mean occupation. -/
theorem thermal (n m : ℝ) (hn : 0 < n) (hm : m ≤ n) :
    log (n+1) + m * log ((n+1)/n) ≤ g n := by
  have a := log_nonneg (show 1 ≤ (n+1)/n from (le_div_iff₀ hn).mpr (by linarith))
  have h := mul_le_mul_of_nonneg_right hm a
  apply (add_le_add_left h (log (n+1))).trans
  rw [log_div (by positivity) hn.ne']
  unfold g
  exact le_of_eq (by ring)

/-- Sum of modal bounds including the classical relative entropy correction. -/
theorem budget {V : Type} [Fintype V] (n m : V → ℝ)
    (hn : ∀ i, 0 < n i) (hm : ∀ i, m i ≤ n i)
    (χ loss : ℝ)
    (comparison : χ + loss ≤ ∑ i, (log (n i+1) + m i * log ((n i+1)/n i))) :
    χ + loss ≤ ∑ i, g (n i) :=
  comparison.trans (Finset.sum_le_sum fun i _ => thermal _ _ (hn i) (hm i))

def gap (x : ℝ) := g x - log (2*x+1)

theorem gap_derivative (x : ℝ) (hx : 0 < x) :
    HasDerivAt gap (log ((x+1)/x) - 2/(2*x+1)) x := by
  have dx := hasDerivAt_id' x
  have y := dx.add_const 1
  have z := (dx.const_mul 2).add_const 1
  unfold gap g
  convert ((y.mul (y.log (by positivity))).sub
    (dx.mul (dx.log hx.ne'))).sub (z.log (by positivity)) using 1
  rw [log_div (by positivity) hx.ne']
  field_simp
  ring

theorem log_mid (u : ℝ) (hu : 1 ≤ u) : 2*(u-1)/(u+1) ≤ log u := by
  let f := fun t : ℝ => log t - 2*(t-1)/(t+1)
  have diff (t : ℝ) (ht : 0 < t) :
      HasDerivAt f ((t-1)^2/(t*(t+1)^2)) t := by
    have dt := hasDerivAt_id' t
    convert (dt.log ht.ne').sub ((((dt.sub_const 1).const_mul 2)).div
        (dt.add_const 1) (by positivity)) using 1
    field_simp
    ring
  have mon := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi (0:ℝ))
    (f := f) (f' := fun t => (t-1)^2/(t*(t+1)^2))
    (fun t ht => (diff t ht).continuousAt.continuousWithinAt)
    (fun t ht => (diff t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => by
      have : 0 < t := interior_subset ht
      positivity)
  have h := mon (show 0 < (1:ℝ) by norm_num) (by exact lt_of_lt_of_le zero_lt_one hu) hu
  simpa [f,sub_nonneg] using h

theorem gap_mono : MonotoneOn gap (Ioi 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi (0:ℝ))
    (f' := fun x => log ((x+1)/x) - 2/(2*x+1))
    (fun x hx => (gap_derivative x hx).continuousAt.continuousWithinAt)
    (fun x hx => (gap_derivative x (interior_subset hx)).hasDerivWithinAt)
  intro x hx
  have h : 0 < x := interior_subset hx
  apply sub_nonneg.mpr
  apply le_trans _ (log_mid _ ((le_div_iff₀ h).mpr (by linarith)))
  exact le_of_eq (by field_simp; ring)

#print axioms oscillator
#print axioms thermal
#print axioms budget
#print axioms gap_derivative
#print axioms log_mid
#print axioms gap_mono
end GaussianInformation

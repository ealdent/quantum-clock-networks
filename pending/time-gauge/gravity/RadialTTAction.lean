import RadialTTRegular

/-! # A positive action, its boundary term and completion of the square -/
noncomputable section
namespace ADM.Quantum.HJ.RadialTT
open Filter Set
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 950000

variable {k r a b : ℝ}

open scoped Interval

def coefficient (k r : ℝ) := k^2 / (r*(1+k*r))

theorem coefficient_eq (hk : 0 < k) (hr : 0 < r) :
    -deriv (U k) r / (r^2*U k r) = coefficient k r := by
  rw [deriv_U,U,dU,coefficient]
  have h := Real.exp_ne_zero (-k*r)
  field_simp

theorem positive (hk : 0 < k) (hr : 0 < r) : 0 < coefficient k r := by
  unfold coefficient
  positivity

theorem finite_part (hk : 0 < k) (hr : 0 < r) :
    coefficient k r - k^2/r = -k^3 / (1+k*r) := by
  unfold coefficient
  field_simp
  ring

theorem subtracted (hk : 0 < k) :
    Tendsto (fun r => coefficient k r - k^2/r) (𝓝[>] 0) (𝓝 (-k^3)) := by
  have e := (continuousAt_const (y := -k^3)).div
    (show ContinuousAt (fun r : ℝ => 1+k*r) 0 by fun_prop) (by simp)
  refine Tendsto.congr' ?_ (show Tendsto (fun r : ℝ => -k^3/(1+k*r)) (𝓝[>] 0)
    (𝓝 (-k^3)) by simpa using e.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  filter_upwards [self_mem_nhdsWithin] with r hr using (finite_part hk hr).symm

def density (k : ℝ) (f : ℝ → ℝ) (r : ℝ) :=
  ((deriv f r)^2+k^2*(f r)^2)/r^2

def boundary (k : ℝ) (f : ℝ → ℝ) (r : ℝ) := coefficient k r * (f r)^2

def defect (k : ℝ) (f : ℝ → ℝ) (r : ℝ) :=
  (deriv f r + r^2 * coefficient k r * f r)^2 / r^2

def action (k a : ℝ) (f : ℝ → ℝ) (r : ℝ) := ∫ s in a..r, density k f s

structure Smooth (f : ℝ → ℝ) : Prop where
  diff : ∀ r, 0 < r → DifferentiableAt ℝ f r
  cont : ∀ r, 0 < r → ContinuousAt (deriv f) r

variable {f : ℝ → ℝ}

theorem control (hk : 0 < k) (hr : 0 < r) (f : ℝ → ℝ) :
    k*boundary k f r ≤ density k f r := by
  have h : 0 ≤ (deriv f r)^2*(1+k*r) + k^2*(f r)^2 := by positivity
  unfold boundary coefficient density
  field_simp
  linarith

theorem boundary_rate (hk : 0 < k) (hr : 0 < r) (h : DifferentiableAt ℝ f r) :
    HasDerivAt (boundary k f) (defect k f r - density k f r) r := by
  have e := (hasDerivAt_id' r).mul (((hasDerivAt_id' r).const_mul k).const_add 1)
  convert ((hasDerivAt_const r (k^2)).div e (by change r*(1+k*r) ≠ 0; positivity)).mul
    (h.hasDerivAt.pow 2) using 1
  unfold defect coefficient density
  norm_num
  field_simp
  ring

theorem action_rate (ha : 0 < a) (hr : 0 < r) (h : Smooth f) (k : ℝ) :
    HasDerivAt (action k a f) (density k f r) r := by
  have e (t : ℝ) (ht : 0 < t) : ContinuousAt (density k f) t :=
    (((h.cont t ht).pow 2).add (((h.diff t ht).continuousAt.pow 2).const_mul _)).div
      (continuousAt_id.pow 2) (pow_ne_zero 2 ht.ne')
  have u : ContinuousOn (density k f) (uIcc a r) :=
    fun t ht => (e t ((lt_min ha hr).trans_le ht.1)).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right u.intervalIntegrable
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi e r hr) (e r hr)

#print axioms coefficient_eq
#print axioms subtracted
#print axioms control
#print axioms boundary_rate
#print axioms action_rate

end ADM.Quantum.HJ.RadialTT

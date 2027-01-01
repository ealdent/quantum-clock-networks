import RadiationReadout
import Mathlib.Tactic.LinearCombination

/-!
Transfer from the disjoint chart representation to the ordinary dk integrals
of the one-particle sector.  Endpoints are irrelevant to Lebesgue integration.
-/

noncomputable section

open Set MeasureTheory
open scoped ComplexConjugate

namespace Radiation

variable {n : ℕ}

/-- Formula used on band j. The packet is extended by zero off the union of bands. -/
def density (j : Fin n) (k : ℝ) : ℝ := Real.exp (-k / 2) / carrier j

/-- Inverse to the band chart, without restricting its domain. -/
def coord (j : Fin n) (k : ℝ) : ℝ := 2 * n * (1 - density j k)

lemma density_pos (j : Fin n) (k : ℝ) : 0 < density j k :=
  div_pos (Real.exp_pos _) (carrier_pos j)

lemma density_continuous (j : Fin n) : Continuous (density j) := by
  unfold density
  fun_prop

lemma density_chart (j : Fin n) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    density j (energy j x) = slope n x := by
  unfold density energy
  rw [show -(-2 * Real.log (carrier j * slope n x)) / 2 =
    Real.log (carrier j * slope n x) by ring,
    Real.exp_log (mul_pos (carrier_pos j) (slope_pos (size_bound j) hx))]
  field_simp [(carrier_pos j).ne']

theorem coord_chart (j : Fin n) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    coord j (energy j x) = x := by
  have hn : (n : ℝ) ≠ 0 := by linarith [size_bound j]
  rw [coord, density_chart j hx, slope]
  field_simp
  ring

theorem chart_coord (j : Fin n) (k : ℝ) : energy j (coord j k) = k := by
  have hn : (n : ℝ) ≠ 0 := by linarith [size_bound j]
  have h : carrier j * slope n (coord j k) = Real.exp (-k / 2) := by
    unfold slope coord density
    field_simp [(carrier_pos j).ne']
    ring
  rw [energy, h, Real.log_exp]
  ring

theorem chart_strict (j : Fin n) : StrictMonoOn (energy j) (Icc (0:ℝ) 1) := by
  intro x _ y hy hxy
  have hn : (0 : ℝ) < 2 * n := by linarith [size_bound j]
  have hs : slope n y < slope n x := by
    unfold slope
    exact div_lt_div_of_pos_right (by linarith) hn
  have h := Real.log_lt_log (mul_pos (carrier_pos j) (slope_pos (size_bound j) hy))
    (mul_lt_mul_of_pos_left hs (carrier_pos j))
  unfold energy
  linarith

lemma band_width_pos (j : Fin n) : energy j 0 < energy j 1 :=
  chart_strict j (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one

/-- The full closed band is covered, so this really is a coordinate on a continuum. -/
theorem chart_image (j : Fin n) :
    energy j '' Icc (0:ℝ) 1 = Icc (energy j 0) (energy j 1) := by
  exact (energy_continuous j).image_Icc_of_monotoneOn zero_le_one (chart_strict j).monotoneOn

lemma energy_deriv (j : Fin n) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivAt (energy j) (2 / (2 * n - x)) x := by
  have hn : (n : ℝ) ≠ 0 := by linarith [size_bound j]
  have hp := mul_pos (carrier_pos j) (slope_pos (size_bound j) hx)
  have hd : HasDerivAt (slope n) (-1 / (2 * n : ℝ)) x := by
    simpa using ((hasDerivAt_id' x).const_sub (2 * n : ℝ)).div_const (2 * n)
  convert (((hd.const_mul (carrier j)).log hp.ne').const_mul (-2)) using 1
  unfold slope
  have hx' : 2 * (n : ℝ) - x ≠ 0 := by linarith [size_bound j, hx.2]
  field_simp [(carrier_pos j).ne']

lemma jacobian (j : Fin n) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    2 / (2 * (n : ℝ) - x) * density j (energy j x) = 1 / (n : ℝ) := by
  have hn : (n : ℝ) ≠ 0 := by linarith [size_bound j]
  have hx' : 2 * (n : ℝ) - x ≠ 0 := by linarith [size_bound j, hx.2]
  rw [density_chart j hx, slope]
  field_simp

/-- A change of variables proved using the fundamental theorem, including the density. -/
theorem integrate_band (j : Fin n) (g : ℝ → ℂ) (hg : Continuous g) :
    (∫ k in energy j 0..energy j 1, (density j k : ℂ) * g k) =
       (∫ x in (0:ℝ)..1, g (energy j x)) / n := by
  let f := fun k => (density j k : ℂ) * g k
  let F := fun y => ∫ k in energy j 0..y, f k
  have hf : Continuous f := Complex.continuous_ofReal.comp (density_continuous j) |>.mul hg
  have hF (y : ℝ) : HasDerivAt F (f y) y :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hd : ∀ x ∈ uIcc (0:ℝ) 1,
      HasDerivAt (F ∘ energy j) (g (energy j x) / n) x := by
    rw [uIcc_of_le zero_le_one]
    intro x hx
    convert (hF (energy j x)).scomp x (energy_deriv j hx) using 1
    have hj := congrArg Complex.ofReal (jacobian j hx)
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_natCast] at hj
    unfold f
    rw [Complex.real_smul, ← mul_assoc, Complex.ofReal_div, hj]
    ring
  have hc : ContinuousOn (fun x => g (energy j x) / n) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (hg.comp_continuousOn (energy_continuous j)).div_const _
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  rw [intervalIntegral.integral_div] at hi
  simpa [F, f] using hi.symm

/-- For a real spectral phase h, the actual state on band j is √ρ_j(k) exp(-i h(k)). -/
def vector (h : ℝ → ℝ) (j : Fin n) (k : ℝ) : ℂ :=
  (Real.sqrt (density j k) : ℂ) * phase (h k)

/-- Direct one-particle inner product, as a sum over non-overlapping dk intervals. -/
def dkPair (n : ℕ) (u v : ℝ → ℝ) : ℂ :=
  ∑ j : Fin n, ∫ k in energy j 0..energy j 1, conj (vector u j k) * vector v j k

lemma dk_integrand (u v : ℝ → ℝ) (j : Fin n) (k : ℝ) :
    conj (vector u j k) * vector v j k =
      (density j k : ℂ) * (conj (phase (u k)) * phase (v k)) := by
  rw [vector, vector, map_mul, Complex.conj_ofReal]
  have hsq : (Real.sqrt (density j k) : ℂ) ^ 2 = (density j k : ℂ) := by
    exact_mod_cast Real.sq_sqrt (density_pos j k).le
  linear_combination (conj (phase (u k)) * phase (v k)) * hsq

theorem dk_transfer (n : ℕ) (u v : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v) :
    dkPair n u v = overlap (n := n)
      (fun j x => phase (u (energy j x))) (fun j x => phase (v (energy j x))) := by
  let g := fun k => conj (phase (u k)) * phase (v k)
  have hg : Continuous g := by unfold g phase; fun_prop
  unfold dkPair overlap pairAt
  simp_rw [dk_integrand]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finset_sum]
  · rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => integrate_band j g hg
  · intro j _
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact hg.comp_continuousOn (energy_continuous j)

/-- The starting vector is an ordinary unit vector for dk. -/
theorem dk_normalized (hn : 0 < n) (h : ℝ → ℝ) (hh : Continuous h) :
    dkPair n h h = 1 := by
  rw [dk_transfer n h h hh hh]
  have hc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hunit (a : ℝ) : conj (phase a) * phase a = 1 := by
    rw [phase_conj, ← phase_add, neg_add_cancel, phase_zero]
  simp [overlap, pairAt, hunit, hc]

theorem dk_ticks (hn : 0 < n) (m l : ℤ) :
    dkPair n (fun k => tick n m * H k) (fun k => tick n l * H k) =
      if l = m then 1 else 0 := by
  have hc : Continuous H := by unfold H; fun_prop
  rw [dk_transfer _ _ _ (continuous_const.mul hc) (continuous_const.mul hc)]
  exact tick_overlap hn m l

theorem dk_fidelity (hn : 0 < n) {m : ℤ} (hm : m ≠ 0) (T : ℝ) :
    ‖dkPair n (fun k => tick n m * H k) (fun k => T * k)‖ ^ 2 ≤ 1 / (n : ℝ) := by
  have hc : Continuous H := by unfold H; fun_prop
  rw [dk_transfer _ _ _ (continuous_const.mul hc) (continuous_const.mul continuous_id')]
  exact auxiliary_fidelity hn hm T

end Radiation

#print axioms Radiation.chart_image
#print axioms Radiation.coord_chart
#print axioms Radiation.chart_coord
#print axioms Radiation.jacobian
#print axioms Radiation.integrate_band
#print axioms Radiation.dk_transfer
#print axioms Radiation.dk_normalized
#print axioms Radiation.dk_ticks
#print axioms Radiation.dk_fidelity

import LatticeChartFlowField

/-! # Residual translation symmetry and the exact moment map

The sign is fixed by the sine-first convention of LatticeCharge.rotate.
Noether's differential identity is proved before imposing invariance.
-/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000

variable {S : Finset Site}

open LocalHessian (phase phase_axis)
open LatticeCharge (rotate_sine rotate_cosine)

def rotationVelocity (j : I) (x : Coord S) : Coord S :=
  fun i b => (i.val.1.val j : ℝ) * (if b = 0 then -x i 1 else x i 0)

def translationVelocity (j : I) (d : Input S) : Input S :=
  (0, rotationVelocity j d.2.1, rotationVelocity j d.2.2)

private theorem orbit_sine (u : Point) (x : Coord S) (i : ↥S) :
    orbit u x i 0 = Real.cos (phase i.val.1.val u) * x i 0 -
      Real.sin (phase i.val.1.val u) * x i 1 := by
  rw [orbit, rotate_sine, extend_at _ _ i.property, extend_at _ _ i.property]

private theorem orbit_cosine (u : Point) (x : Coord S) (i : ↥S) :
    orbit u x i 1 = Real.sin (phase i.val.1.val u) * x i 0 +
      Real.cos (phase i.val.1.val u) * x i 1 := by
  rw [orbit, rotate_cosine, extend_at _ _ i.property, extend_at _ _ i.property]

private theorem zero_orbit (x : Coord S) : orbit 0 x = x := by
  funext i b
  fin_cases b <;> simp [orbit_sine, orbit_cosine, phase]

/-- Passing from invariance for pairs of points in a chart neighborhood
to the pointwise germ hypothesis does not require an invariant chart domain. -/
theorem invariant_germ_of_neighborhood {H : Input S → ℝ} {d₀ : Input S}
    {U : Set (Input S)} (hU : U ∈ 𝓝 d₀)
    (hi : ∀ d ∈ U, ∀ u : Point, action u d ∈ U → H (action u d) = H d) :
    ∀ᶠ d in 𝓝 d₀, ∀ᶠ u in 𝓝 (0 : Point), H (action u d) = H d := by
  have hcont (x : Coord S) : Continuous (fun u => orbit u x) := by
    refine continuous_pi fun i => continuous_pi fun b => ?_
    fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, orbit_sine, orbit_cosine, phase] <;>
      fun_prop
  filter_upwards [eventually_eventually_nhds.mpr hU] with d hd
  have hc : Continuous (fun u => action u d) :=
    continuous_const.prodMk ((hcont d.2.1).prodMk (hcont d.2.2))
  have ht : Tendsto (fun u => action u d) (𝓝 0) (𝓝 d) := by
    simpa only [show action 0 d = d by simp [action, zero_orbit]] using hc.tendsto 0
  exact (ht.eventually hd).mono (hi d hd.self_of_nhds)

private theorem orbit_hasDerivAt (j : I) (x : Coord S) :
    HasDerivAt (fun r : ℝ => orbit (r • axis j) x) (rotationVelocity j x) 0 := by
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun b => ?_
  have he (r : ℝ) : phase i.val.1.val (r • axis j) = (i.val.1.val j : ℝ) * r := by
    simpa [phase] using phase_axis i.val.1.val 0 j r
  have h := (hasDerivAt_id' (0 : ℝ)).const_mul (i.val.1.val j : ℝ)
  fin_cases b
  · simp only [Fin.zero_eta, orbit_sine, he]
    simpa [rotationVelocity] using
      (h.cos.mul_const (x i 0)).sub (h.sin.mul_const (x i 1))
  · simp only [Fin.mk_one, orbit_cosine, he]
    simpa [rotationVelocity] using
      (h.sin.mul_const (x i 0)).add (h.cos.mul_const (x i 1))

theorem action_axis_hasDerivAt (j : I) (d : Input S) :
    HasDerivAt (fun r : ℝ => action (r • axis j) d) (translationVelocity j d) 0 :=
  (hasDerivAt_const (0 : ℝ) d.1).prodMk
    ((orbit_hasDerivAt j d.2.1).prodMk (orbit_hasDerivAt j d.2.2))

/-- Only invariance along the germ of each translation at the datum is needed. -/
theorem translation_fderiv_zero {H : Input S → ℝ} {d : Input S}
    (hH : DifferentiableAt ℝ H d)
    (hi : ∀ᶠ u in 𝓝 (0 : Point), H (action u d) = H d) (j : I) :
    fderiv ℝ H d (translationVelocity j d) = 0 := by
  have h0 : d = action ((0 : ℝ) • axis j) d := by simp [action, zero_orbit]
  have h := hH.hasFDerivAt.comp_hasDerivAt_of_eq 0 (action_axis_hasDerivAt j d) h0
  have ht : Tendsto (fun r : ℝ => r • axis j) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.smul (continuous_const (y := axis j))).tendsto (0 : ℝ)
  exact h.unique ((hasDerivAt_const 0 (H d)).congr_of_eventuallyEq (ht.eventually hi))

/-- Restrict the original finite charge sum to the coordinates of the chart. -/
theorem moment_coord_sum (d : Input S) (j : I) :
    moment d j = ∑ i : ↥S, (i.val.1.val j : ℝ) *
      (d.2.1 i 0 * d.2.2 i 1 - d.2.1 i 1 * d.2.2 i 0) := by
  rw [moment, LatticeCharge.charge, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [LatticeCharge.angular, extend_at _ _ i.property]

variable {κ : ℝ} {H : Input S → ℝ} {γ : ℝ → Input S} {t : ℝ}

/-- Exact torque formula for a possibly noninvariant, time-dependent Hamiltonian. -/
theorem moment_hasDerivAt (h : HasDerivAt γ (canonicalField κ H (γ t)) t) (j : I) :
    HasDerivAt (fun r => moment (γ r) j)
      (-κ * fderiv ℝ H (γ t) (translationVelocity j (γ t))) t := by
  obtain ⟨_,hx,hp⟩ := canonicalField_iff.mp h
  simp_rw [moment_coord_sum]
  rw [translationVelocity, vertical_fderiv, Finset.mul_sum]
  refine HasDerivAt.fun_sum fun i _ => ?_
  convert (((hx i 0).mul (hp i 1)).sub ((hx i 1).mul (hp i 0))).const_mul
    (i.val.1.val j : ℝ) using 1
  simp [Fin.sum_univ_two, rotationVelocity]
  ring

theorem moment_hasDerivAt_zero (h : HasDerivAt γ (canonicalField κ H (γ t)) t)
    (hH : DifferentiableAt ℝ H (γ t))
    (hi : ∀ᶠ u in 𝓝 (0 : Point), H (action u (γ t)) = H (γ t)) (j : I) :
    HasDerivAt (fun r => moment (γ r) j) 0 t := by
  simpa only [translation_fderiv_zero hH hi j, mul_zero] using moment_hasDerivAt h j

/-- All three charges are conserved on any connected open time domain. -/
theorem moment_conserved {U : Set ℝ} (ho : IsOpen U) (hc : IsPreconnected U)
    (h : ∀ r ∈ U, HasDerivAt γ (canonicalField κ H (γ r)) r)
    (hH : ∀ r ∈ U, DifferentiableAt ℝ H (γ r))
    (hi : ∀ r ∈ U, ∀ᶠ u in 𝓝 (0 : Point), H (action u (γ r)) = H (γ r))
    {s : ℝ} (ht : t ∈ U) (hs : s ∈ U) : moment (γ t) = moment (γ s) := by
  funext j
  have hz (r : ℝ) (hr : r ∈ U) :=
    moment_hasDerivAt_zero (h r hr) (hH r hr) (hi r hr) j
  exact ho.is_const_of_deriv_eq_zero hc
    (fun r hr => (hz r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hz r hr).deriv) ht hs

#print axioms invariant_germ_of_neighborhood
#print axioms action_axis_hasDerivAt
#print axioms translation_fderiv_zero
#print axioms moment_coord_sum
#print axioms moment_hasDerivAt
#print axioms moment_hasDerivAt_zero
#print axioms moment_conserved
end ADM.Quantum.LatticeChart

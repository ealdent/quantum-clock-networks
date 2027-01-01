import SplitOrbitLoopProfile

/-! # Repetition at the inverse-square-root scale -/
noncomputable section
namespace ADM.Split.Finite.GNS.Orbit.Loop
open MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace Asymptotics
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000

/-- The little-o hypothesis on the sum follows from four individual tests.
The two tests after an ideal pulse may move with the scale. -/
theorem gap_littleO {ι : Type*} {l : Filter ι} {A B : ι → Pulse}
    {f g : ι → TorusSpace.R} {v : H} {r : ι → ℝ}
    (hB : (fun i => dist (B i v) (R (g i) v)) =o[l] r)
    (hAB : (fun i => dist (A i (R (g i) v)) (R (f i) (R (g i) v))) =o[l] r)
    (hA : (fun i => dist (A i v) (R (f i) v)) =o[l] r)
    (hBA : (fun i => dist (B i (R (f i) v)) (R (g i) (R (f i) v))) =o[l] r) :
    (fun i => gap (A i) (B i) (f i) (g i) v) =o[l] r :=
  (hB.add hAB).add (hA.add hBA)

/-- At any given scale one of the four tests costs at least a quarter of
any certified lower bound on the total error. -/
theorem large_test (A B : Pulse) (f g : TorusSpace.R) (v : H)
    {c : ℝ} (hc : c < gap A B f g v) :
    c/4 < dist (B v) (R g v) ∨ c/4 < dist (A (R g v)) (R f (R g v)) ∨
    c/4 < dist (A v) (R f v) ∨ c/4 < dist (B (R f v)) (R g (R f v)) := by
  unfold gap at hc
  by_contra! h
  linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]

def sampledGap (A B : ℕ → Pulse) (f g : TorusSpace.R) (v : H) (j : ℕ) : ℝ :=
  gap (A j) (B j) ((Real.sqrt (j : ℝ))⁻¹ • f) ((Real.sqrt (j : ℝ))⁻¹ • g) v

def repeated (A B : ℕ → Pulse) (v : H) (j : ℕ) : H :=
  (loop (A j) (B j))^[j] v

theorem repeated_le (A B : ℕ → Pulse) (f g : TorusSpace.R) (v : H) (j : ℕ) :
    dist (repeated A B v j) v ≤ (j : ℝ) * sampledGap A B f g v j :=
  loops_le _ _ _ _ _ _

theorem repeated_limit {A B : ℕ → Pulse} {f g : TorusSpace.R} {v : H}
    (h : sampledGap A B f g v =o[atTop] (fun j : ℕ => (j : ℝ)⁻¹)) :
    Tendsto (repeated A B v) atTop (𝓝 v) := by
  have h' : Tendsto (fun j : ℕ => (j : ℝ) * sampledGap A B f g v j) atTop (𝓝 0) := by
    have e : ∀ᶠ j : ℕ in atTop, (j : ℝ)⁻¹ = 0 → sampledGap A B f g v j = 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
      exact fun he => False.elim ((by positivity : 0 < (j : ℝ)⁻¹).ne' he)
    simpa only [div_inv_eq_mul, mul_comm] using (Asymptotics.isLittleO_iff_tendsto' e).mp h
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (repeated_le A B f g v) h')

/-- A successful reproduction even of the output profile forces a positive
lower bound on the accumulated error, for every nonzero boost and input. -/
theorem repeated_floor (A B : ℕ → Pulse) (f g : TorusSpace.R) (v : H) (t : ℝ)
    (h : Tendsto (fun j => profile (repeated A B v j)) atTop (𝓝 (profile (U t v))))
    {c : ℝ} (hc : c < dist (profile (U t v)) (profile v)) :
    ∀ᶠ j : ℕ in atTop, c < (j : ℝ) * sampledGap A B f g v j := by
  filter_upwards [(h.dist (tendsto_const_nhds (x := profile v))).eventually (lt_mem_nhds hc)]
    with j hj
  exact lt_of_lt_of_le hj ((profile_le _ _).trans (repeated_le A B f g v j))

theorem no_repeated_profile {A B : ℕ → Pulse} {f g : TorusSpace.R} {v : H}
    (h : sampledGap A B f g v =o[atTop] (fun j : ℕ => (j : ℝ)⁻¹))
    {t : ℝ} (ht : t ≠ 0) (hv : v ≠ 0) :
    ¬ Tendsto (fun j => profile (repeated A B v j)) atTop (𝓝 (profile (U t v))) := by
  intro hh
  have he := tendsto_nhds_unique hh ((profile_continuous.tendsto v).comp (repeated_limit h))
  exact hv (profile_fixed_zero ht v he)

theorem no_repeated_target {A B : ℕ → Pulse} {f g : TorusSpace.R} {v : H}
    (h : sampledGap A B f g v =o[atTop] (fun j : ℕ => (j : ℝ)⁻¹))
    {t : ℝ} (ht : t ≠ 0) (hv : v ≠ 0) :
    ¬ Tendsto (repeated A B v) atTop (𝓝 (U t v)) :=
  fun hh => no_repeated_profile h ht hv ((profile_continuous.tendsto _).comp hh)

/-- Allowing an arbitrary overall phase on each output cannot evade the test. -/
theorem no_repeated_phase {A B : ℕ → Pulse} {f g : TorusSpace.R} {v : H}
    (h : sampledGap A B f g v =o[atTop] (fun j : ℕ => (j : ℝ)⁻¹))
    {t : ℝ} (ht : t ≠ 0) (hv : v ≠ 0) (c : ℕ → ℂ) (hc : ∀ j, ‖c j‖ = 1) :
    ¬ Tendsto (fun j => c j • repeated A B v j) atTop (𝓝 (U t v)) := by
  intro hh
  exact no_repeated_profile h ht hv
    (((profile_continuous.tendsto _).comp hh).congr (fun j => profile_phase (hc j) _))

#print axioms gap_littleO
#print axioms large_test
#print axioms sampledGap
#print axioms repeated
#print axioms repeated_le
#print axioms repeated_limit
#print axioms repeated_floor
#print axioms no_repeated_profile
#print axioms no_repeated_target
#print axioms no_repeated_phase

end ADM.Split.Finite.GNS.Orbit.Loop

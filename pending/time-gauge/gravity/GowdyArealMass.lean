import GowdyArealMassAction

/-! # Evolution of the signed homogeneous canonical pair

The position is the spatial mean field. The momentum is the integral
of the density from the action. A fixed positive scale cancels out
of the ratio of physical areas, and fixes the mass in the clock rate. -/

noncomputable section
namespace ADM.Gowdy.ArealMass
open Real Back Cauchy ArealMean
open OrbitFourier (mean)
set_option maxHeartbeats 760000

variable {ε L R s T : ℝ} {d e : Data} {f : Wave}

/-- Signed free-evolution parameter between two positive areas. -/
def elapsed (ε L s T : ℝ) := ε * log (T/s) / M L

theorem elapsed_area (ε : ℝ) (hL : 0 < L) (s T : ℝ) :
    elapsed ε L (s/L) (T/L) = elapsed ε L s T := by
  rw [elapsed,elapsed,div_div_div_cancel_right₀ hL.ne']

theorem p₀_trace (ε L : ℝ) (h : Trace d s f.field) :
    p₀ ε L d = ε * M L * v f s := by
  rw [p₀_eq,(coordinates_trace h).2]

theorem p₀_invariant (ε L : ℝ) (hs : 0 < s) (hT : 0 < T)
    (hd : Trace d s f.field) (he : Trace e T f.field) :
    p₀ ε L e = p₀ ε L d := by
  rw [p₀_trace ε L he,p₀_trace ε L hd,v_eq f hs hT]

theorem evolution (hε : ε^2 = 1) (hL : 0 < L) (hs : 0 < s) (hT : 0 < T)
    (h : Trace d s f.field) :
    m f T = m f s + p₀ ε L d * elapsed ε L s T := by
  rw [m_eq f hs hT,p₀_trace ε L h,elapsed]
  apply congrArg (m f s + ·)
  symm
  calc
    _ = M L * (ε^2 * (v f s * log (T/s))) / M L := by ring
    _ = _ := by rw [hε,one_mul,mul_div_cancel_left₀ _ (M_pos hL).ne']

theorem flow (hε : ε^2 = 1) (hL : 0 < L) (hd : d.Circle) (hs : 0 < s) (hT : 0 < T) :
    mean (d.flow hs hT).g = mean d.g + p₀ ε L d * elapsed ε L s T ∧
      p₀ ε L (d.flow hs hT) = p₀ ε L d := by
  let F := Data.toWave hd hs
  have hi : Trace d s F.field := d.solution_initial hs
  have he : Trace (d.flow hs hT) T F.field := d.flow_trace hs hT
  rw [← (coordinates_trace he).1,← (coordinates_trace hi).1]
  exact ⟨evolution hε hL hs hT hi,p₀_invariant ε L hs hT hi he⟩

theorem physical_evolution {r : ℝ} (hε : ε^2 = 1) (hL : 0 < L) (hr : 0 < r)
    (hR : 0 < R) (h : Trace d (r/L) f.field) :
    m f (R/L) = m f (r/L) + p₀ ε L d * elapsed ε L r R ∧
      (∫ x in 0..2*π, ArealAction.canonical ε L f.field R x) = p₀ ε L d := by
  constructor
  · rw [evolution hε hL (div_pos hr hL) (div_pos hR hL) h,elapsed_area ε hL]
  have he := snapshot_trace f.smooth (div_pos hR hL)
  rw [← p₀_invariant ε L (div_pos hr hL) (div_pos hR hL) h he,p₀_integral]
  apply intervalIntegral.integral_congr
  exact fun x _ => canonical_trace ε he x

theorem log_evolution (hε : ε^2 = 1) (hL : 0 < L) (hs : 0 < s)
    (h : Trace d s f.field) (τ : ℝ) :
    m f (s * exp τ) = m f s + ε * p₀ ε L d / M L * τ := by
  rw [evolution hε hL hs (mul_pos hs (exp_pos τ)) h,elapsed,
    mul_div_cancel_left₀ _ hs.ne',log_exp]
  ring

/-- Along log area the observed mean velocity is exactly the momentum derivative
of the signed homogeneous Hamiltonian term. -/
theorem hamilton_rate (hε : ε^2 = 1) (hL : 0 < L) (hs : 0 < s)
    (h : Trace d s f.field) (τ : ℝ) :
    HasDerivAt (fun u => m f (s * exp u))
      (deriv (fun p : ℝ => ε * p^2 / (2 * M L)) (p₀ ε L d)) τ := by
  rw [(homogeneous_rate _ _ _).deriv]
  simp_rw [log_evolution hε hL hs h]
  simpa only [mul_one] using
    (((hasDerivAt_id' τ).const_mul (ε * p₀ ε L d / M L)).const_add (m f s))

#print axioms elapsed
#print axioms elapsed_area
#print axioms p₀_trace
#print axioms p₀_invariant
#print axioms evolution
#print axioms flow
#print axioms physical_evolution
#print axioms log_evolution
#print axioms hamilton_rate

end ADM.Gowdy.ArealMass

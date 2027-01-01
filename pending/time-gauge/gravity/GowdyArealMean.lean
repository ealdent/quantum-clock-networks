import GowdyArealMeanData

/-! # The mean-free wave and the exact Cauchy evolution

Subtracting the homogeneous solution fixed by the two means at t = 1
removes precisely the spatial averages on every positive slice. -/

noncomputable section
namespace ADM.Gowdy.ArealMean
open Real Back Cauchy
open OrbitFourier (mean)
set_option maxHeartbeats 760000

variable {s t : ℝ} {d e : Data} {f : Wave}

/-- Subtract a single exact homogeneous solution for the entire time axis. -/
def centerWave (f : Wave) : Wave where
  field := f.field - homogeneous (m f 1) (v f 1)
  smooth := ContDiffOn.sub f.smooth (homogeneous_smooth _ _)
  solves := f.solves.sub (homogeneous_solves _ _) f.smooth.regular
    (homogeneous_smooth _ _).regular
  periodic := by
    intro u hu x
    simp only [Pi.sub_apply,homogeneous,f.periodic u hu x]

theorem centerWave_field (f : Wave) (ht : 0 < t) (x : ℝ) :
    (centerWave f).field (t,x) = f.field (t,x) - m f t := by
  rw [m_eq f zero_lt_one ht,div_one]
  rfl

theorem centerWave_momentum (f : Wave) (ht : 0 < t) (x : ℝ) :
    t * dt (centerWave f).field (t,x) = t * dt f.field (t,x) - v f t := by
  have h : dt (centerWave f).field (t,x) =
      dt f.field (t,x) - dt (homogeneous (m f 1) (v f 1)) (t,x) :=
    ((f.smooth.regular.t (t,x) ht).sub
      ((homogeneous_smooth (m f 1) (v f 1)).regular.t (t,x) ht)).deriv
  rw [h,homogeneous_t _ _ (t,x) ht,v_eq f zero_lt_one ht,mul_sub]
  exact congrArg (t * dt f.field (t,x) - ·) (mul_div_cancel₀ _ ht.ne')

theorem centerWave_trace (h : Trace d t f.field) (ht : 0 < t) :
    Trace (center d) t (centerWave f).field := by
  intro x
  obtain ⟨hg,hp⟩ := coordinates_trace h
  rw [centerWave_field f ht,centerWave_momentum f ht,(h x).1,(h x).2,hg,hp]
  exact ⟨rfl,rfl⟩

theorem centerWave_means (f : Wave) (ht : 0 < t) :
    m (centerWave f) t = 0 ∧ v (centerWave f) t = 0 := by
  obtain ⟨hg,hp⟩ := coordinates_trace (f := centerWave f)
    (centerWave_trace (f := f) (snapshot_trace f.smooth ht) ht)
  rw [hg,hp]
  exact center_means _

theorem flow_center (hd : d.Circle) (hs : 0 < s) (ht : 0 < t) :
    (center d).flow hs ht = center (d.flow hs ht) := by
  let F := Data.toWave hd hs
  have h₀ := centerWave_trace (f := F) (d.solution_initial hs) hs
  have h₁ := centerWave_trace (f := F) (d.flow_trace hs ht) ht
  have he := ((center d).solution_initial hs).unique h₀
    ((center d).solution_c2 hs) (centerWave F).smooth
    ((center d).solution_wave hs) (centerWave F).solves
    ((center d).solution_period (center_circle hd) hs) (centerWave F).periodic hs
  exact ((center d).flow_trace hs ht).eq h₁ ht he

theorem charge_center (f : Wave) (ht : 0 < t) :
    charge f.field t = charge (centerWave f).field t := by
  have h := snapshot_trace f.smooth ht
  rw [h.charge,(centerWave_trace (f := f) h ht).charge]
  exact momentum_split (h.circle f.periodic ht)

theorem pairing_split (f g : Wave) (ht : 0 < t) :
    pairing f g t = 2*π * (m f t * v g t - v f t * m g t) +
      pairing (centerWave f) (centerWave g) t := by
  have h := snapshot_trace f.smooth ht
  have k := snapshot_trace g.smooth ht
  rw [Data.pairing_trace f g h k,Data.pairing_trace (centerWave f) (centerWave g)
    (centerWave_trace (f := f) h ht) (centerWave_trace (f := g) k ht)]
  exact omega_split _ _

/-- An exact inversion from a known reference slice and nonzero mean momentum. -/
theorem read_time (f : Wave) (hs : 0 < s) (ht : 0 < t) (hv : v f s ≠ 0) :
    s * exp ((m f t - m f s) / v f s) = t := by
  rw [m_eq f hs ht,add_sub_cancel_left,mul_div_cancel_left₀ _ hv,
    exp_log (div_pos ht hs),mul_div_cancel₀ _ hs.ne']

/-- Every real clock reading occurs at the positive area given by the inverse. -/
theorem read_mean (f : Wave) (hs : 0 < s) (hv : v f s ≠ 0) (q : ℝ) :
    m f (s * exp ((q - m f s) / v f s)) = q := by
  rw [m_eq f hs (mul_pos hs (exp_pos _)),mul_div_cancel_left₀ _ hs.ne',log_exp,
    mul_div_cancel₀ _ hv]
  ring

theorem mean_clock_iff (f : Wave) (hs : 0 < s) :
    Set.InjOn (m f) (Set.Ioi 0) ↔ v f s ≠ 0 := by
  constructor
  · intro hi hz
    have h := m_eq f hs (show 0 < s + 1 by positivity)
    rw [hz,zero_mul,add_zero] at h
    have he := hi (show s + 1 ∈ Set.Ioi (0 : ℝ) from by change 0 < s + 1; positivity)
      (show s ∈ Set.Ioi (0 : ℝ) from hs) h
    linarith
  intro hv t ht u hu he
  have h := read_time f hs ht hv
  rw [he,read_time f hs hu hv] at h
  exact h.symm

theorem global_clock_iff (f : Wave) (hs : 0 < s) :
    Set.BijOn (m f) (Set.Ioi 0) Set.univ ↔ v f s ≠ 0 := by
  constructor
  · exact fun h => (mean_clock_iff f hs).mp h.injOn
  intro hv
  refine ⟨fun _ _ => Set.mem_univ _,(mean_clock_iff f hs).mpr hv,?_⟩
  intro q _
  exact ⟨_,mul_pos hs (exp_pos _),read_mean f hs hv q⟩

#print axioms centerWave
#print axioms centerWave_field
#print axioms centerWave_momentum
#print axioms centerWave_trace
#print axioms centerWave_means
#print axioms flow_center
#print axioms charge_center
#print axioms pairing_split
#print axioms read_time
#print axioms read_mean
#print axioms mean_clock_iff
#print axioms global_clock_iff

end ADM.Gowdy.ArealMean

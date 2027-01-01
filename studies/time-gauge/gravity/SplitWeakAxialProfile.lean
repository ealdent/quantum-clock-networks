import SplitAxialVacuum

/-! # Smooth continuum probes of a high-frequency axial wave -/
noncomputable section
namespace ADM.Split.WeakAxial
open SplitLimit TorusSpace Finset Filter SplitADM
open AxialData (Longitudinal smoothTrace smoothGeneral)
open Dispersion (cosProfile)
open scoped Topology BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

/-- A fixed-amplitude wave with natural angular frequency on the first circle. -/
def profile (A : ℝ) (k : ℕ) : R := A • cosProfile k 0

theorem eval_profile (A : ℝ) (k : ℕ) (x : Point) :
    eval x (profile A k) = A * Real.cos (k * x 0) := by
  rw [profile, map_smul, smul_eq_mul]
  change A * Real.cos ((↑(k : ℤ) : ℝ) * x 0 + 0) = _
  rw [Int.cast_natCast,add_zero]

theorem longitudinal (A : ℝ) (k : ℕ) : Longitudinal (profile A k) := by
  intro x y h
  rw [eval_profile,eval_profile,h]

private def sine (k : ℕ) : R := cosProfile k (-(Real.pi/2))

private theorem eval_sine (k : ℕ) (x : Point) :
    eval x (sine k) = Real.sin (k * x 0) := by
  change Real.cos ((↑(k : ℤ) : ℝ) * x 0 + -(Real.pi/2)) = _
  rw [Int.cast_natCast,←sub_eq_add_neg,Real.cos_sub_pi_div_two]

private theorem d_sine (k : ℕ) :
    chart.d 0 (sine k) = (k : ℝ) • cosProfile k 0 := by
  apply eval_ext
  intro x
  have h := hasDerivAt_axis 0 (sine k) x 0
  simp only [eval_sine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,axis,↓reduceIte,
    mul_one,zero_smul,add_zero] at h
  have h' := (((hasDerivAt_id' (0 : ℝ)).const_add (x 0)).const_mul (k : ℝ)).sin
  rw [map_smul,smul_eq_mul]
  change _ = (k : ℝ) * Real.cos ((↑(k : ℤ) : ℝ) * x 0 + 0)
  rw [Int.cast_natCast,add_zero,mul_comm]
  simpa only [add_zero,mul_one] using h.unique h'

private theorem sine_bound (g : R) (k : ℕ) :
    |avg (sine k * g)| ≤ avg (g^2 + 1) := by
  have ha : 0 < avg ((g^2 + 1) + sine k * g) := by
    apply avg_pos
    intro x
    simp only [map_add,map_pow,map_one,map_mul,eval_sine]
    nlinarith [sq_nonneg (eval x g + Real.sin (k * x 0)),Real.sin_sq_le_one (k * x 0)]
  have hb : 0 < avg ((g^2 + 1) - sine k * g) := by
    apply avg_pos
    intro x
    simp only [map_sub,map_add,map_pow,map_one,map_mul,eval_sine]
    nlinarith [sq_nonneg (eval x g - Real.sin (k * x 0)),Real.sin_sq_le_one (k * x 0)]
  rw [map_add] at ha
  rw [map_sub] at hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- One integration by parts gives a bound independent of the frequency
after multiplication by that frequency. -/
theorem profile_bound (A : ℝ) (f : R) {k : ℕ} (hk : 0 < k) :
    |avg (f * profile A k)| ≤ |A| * avg ((chart.d 0 f)^2 + 1) / (k : ℝ) := by
  have h := stokes 0 (f * sine k)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,d_sine,mul_smul_comm,map_add,
    map_smul,smul_eq_mul,add_eq_zero_iff_eq_neg] at h
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [profile,mul_smul_comm,map_smul,smul_eq_mul,abs_mul,le_div_iff₀ hk',
    mul_assoc, mul_comm _ (k : ℝ),←abs_of_pos hk',←abs_mul,h,abs_neg]
  exact mul_le_mul_of_nonneg_left (sine_bound _ _) (abs_nonneg _)

theorem profile_weak (A : ℝ) (f : R) :
    Tendsto (fun k : ℕ => avg (f * profile A k)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun k : ℕ => |A| * avg ((chart.d 0 f)^2 + 1) / (k : ℝ))
    ?_ (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  rw [Real.norm_eq_abs]
  exact profile_bound A f hk

/-- Squaring the wave adds a constant and a second harmonic to the trace. -/
theorem trace_exact (A : ℝ) (k : ℕ) :
    smoothTrace 1 (profile A k) 0 =
      algebraMap ℝ R (1/2 + A^2) + profile (A^2) (2*k) := by
  apply eval_ext
  intro x
  rw [AxialData.eval_smoothTrace,AxialData.solve,eval_profile,map_zero,map_add,
    AlgHom.commutes,eval_profile,Nat.cast_mul,Nat.cast_ofNat,mul_assoc,Real.cos_two_mul]
  simp only [Algebra.algebraMap_self,RingHom.id_apply]
  ring

theorem trace_weak (A : ℝ) (f : R) :
    Tendsto (fun k : ℕ => avg (f * smoothTrace 1 (profile A k) 0)) atTop
      (𝓝 (avg (f * algebraMap ℝ R (1/2 + A^2)))) := by
  have ht : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ 2*k by omega) tendsto_id
  simp only [trace_exact,mul_add,map_add avg]
  simpa only [Function.comp_def,add_zero] using
    (tendsto_const_nhds (x := avg (f * algebraMap ℝ R (1/2 + A^2)))).add
      ((profile_weak (A^2) f).comp ht)

#print axioms profile
#print axioms eval_profile
#print axioms longitudinal
#print axioms profile_bound
#print axioms profile_weak
#print axioms trace_exact
#print axioms trace_weak

end ADM.Split.WeakAxial

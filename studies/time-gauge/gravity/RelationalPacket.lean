import RelationalLapse

/- A family of normalizable packets. Any fixed compact range of physical
   momenta lies in the flat part of one packet. In particular the solution
   map is onto the physical test space, already on simple tensors. -/
noncomputable section
namespace Relational.Continuum
open MeasureTheory Filter Kasner
open scoped InnerProductSpace Topology

abbrev Line := State (volume : Measure ℝ)
def tent : Line := Sloped.hill volume 0

theorem peak : tent 0 = 1 := by
  show ((max 0 (1 - dist (0 : ℝ) 0) : ℝ) : ℂ) = 1
  simp

theorem tent_ne : tent ≠ 0 := fun h => by
  have q : tent 0 = 0 := congrArg (fun f : Line => f 0) h
  exact one_ne_zero (peak.symm.trans q)

def profile : Line :=
  ⟨fun z => (Real.exp (z / 2) : ℂ) * ((‖tent z‖ ^ 2 : ℝ) : ℂ) / ((‖tent‖ ^ 2 : ℝ) : ℂ),
    ((Complex.continuous_ofReal.comp (by fun_prop)).mul
      (Complex.continuous_ofReal.comp (tent.2.1.norm.pow 2))).div_const _,
    HasCompactSupport.intro tent.2.2 fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]⟩

theorem profile_unit : ∫ z : ℝ, weight z * profile z = 1 := by
  have e : ∀ z : ℝ, weight z * profile z = ((‖tent z‖ ^ 2 : ℝ) : ℂ) / ((‖tent‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    show weight z * ((Real.exp (z / 2) : ℂ) * _ / _) = _
    rw [weight, ← mul_div_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      show -z / 2 + z / 2 = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_mul]
  simp only [e]
  rw [integral_div, integral_complex_ofReal, ← Kasner.sq tent,
    div_self (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr tent_ne)))]

/-- A packet equal to one on the chosen volume-momentum band. -/
def plateau (R : ℝ) : Line :=
  ⟨fun p => ((min 1 (max 0 (1 + R - |p|)) : ℝ) : ℂ), by fun_prop,
    HasCompactSupport.intro (isCompact_closedBall 0 (1 + R)) fun p hp => by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hp
      rw [max_eq_left (by linarith), min_eq_right zero_le_one, Complex.ofReal_zero]⟩

theorem plateau_one (R p : ℝ) (h : |p| ≤ R) : plateau R p = 1 := by
  show ((min 1 (max 0 (1 + R - |p|)) : ℝ) : ℂ) = 1
  rw [min_eq_left (le_max_of_le_right (by linarith)), Complex.ofReal_one]

def raw (R : ℝ) : Wave :=
  ⟨fun y => plateau R y.1 * profile y.2, ((plateau R).2.1.comp continuous_fst).mul
    (profile.2.1.comp continuous_snd),
    HasCompactSupport.intro ((plateau R).2.2.prod profile.2.2) fun y hy => by
      by_contra n
      exact hy ⟨subset_tsupport _ (left_ne_zero_of_mul n), subset_tsupport _ (right_ne_zero_of_mul n)⟩⟩

theorem raw_value (R : ℝ) (v : Wave) (x : Pair) :
    η (pack (raw R) v) x = plateau R (radius x) * v x := by
  rw [η_at]
  calc
    _ = (∫ z : ℝ, weight z * profile z) * (plateau R (radius x) * v x) := by
      rw [← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      show weight z * (v x * (plateau R (radius x) * profile z)) = _
      ring
    _ = _ := by rw [profile_unit, one_mul]

theorem raw_ne {R : ℝ} (h : 0 ≤ R) : raw R ≠ 0 := by
  intro eq
  have e : ∀ z : ℝ, profile z = 0 := fun z => by
    have r : plateau R 0 * profile z = 0 := congrArg (fun f : Wave => f (0,z)) eq
    rwa [plateau_one R _ (by simpa using h), one_mul] at r
  have := profile_unit
  simp [e] at this

def packet (R : ℝ) : Wave := ((‖raw R‖⁻¹ : ℝ) : ℂ) • raw R

theorem packet_unit_norm {R : ℝ} (h : 0 ≤ R) : ‖packet R‖ = 1 := by
  rw [packet, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (raw_ne h))]

theorem packet_value (R : ℝ) (v : Wave) (x : Pair) :
    η (pack (packet R) v) x = ((‖raw R‖⁻¹ : ℝ) : ℂ) * (plateau R (radius x) * v x) := by
  have e : pack (packet R) v = ((‖raw R‖⁻¹ : ℝ) : ℂ) • pack (raw R) v :=
    Kasner.ext fun q => by simp only [pack_at, packet, smul_at]; ring
  rw [e, map_smul, smul_at, raw_value]

def InBand (R : ℝ) (v : Wave) := ∀ x, v x ≠ 0 → radius x ≤ R

theorem some_band (v : Wave) : ∃ R, 0 ≤ R ∧ InBand R v := by
  obtain ⟨r, h⟩ := (v.2.2.image cr).bddAbove
  exact ⟨max 0 r, le_max_left _ _, fun x hx =>
    (h (Set.mem_image_of_mem radius (subset_tsupport _ hx))).trans (le_max_right _ _)⟩

theorem in_band {R : ℝ} {v : Wave} (band : InBand R v) :
    η (pack (packet R) v) = ((‖raw R‖⁻¹ : ℝ) : ℂ) • v := by
  refine Kasner.ext fun x => ?_
  rw [packet_value, smul_at]
  by_cases n : v x = 0
  · simp [n]
  · rw [plateau_one R _ (by rw [abs_of_nonneg (show 0 ≤ radius x from Real.sqrt_nonneg _)]; exact band x n), one_mul]

/-- Every compact physical wave has a representative with a normalized
    clock packet. The same packet suffices throughout a fixed band. -/
theorem represent (v : Wave) : ∃ g w : Wave, ‖g‖ = 1 ∧ η (pack g w) = v := by
  obtain ⟨R, h, band⟩ := some_band v
  refine ⟨packet R, (‖raw R‖ : ℂ) • v, packet_unit_norm h, ?_⟩
  rw [map_smul, map_smul, in_band band, smul_smul, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr (raw_ne h)), Complex.ofReal_one, one_smul]

theorem onto : Function.Surjective η := fun v => by
  obtain ⟨g, w, _, e⟩ := represent v
  exact ⟨pack g w, e⟩

theorem nontrivial : ∃ x : Wave, x ≠ 0 := by
  refine ⟨Sloped.hill μ 0, fun h => ?_⟩
  have e : ((max 0 (1 - dist (0 : Pair) 0) : ℝ) : ℂ) = 0 := congrArg (fun f : Wave => f 0) h
  simp at e

#print axioms in_band
#print axioms represent
#print axioms onto
#print axioms nontrivial
end Relational.Continuum

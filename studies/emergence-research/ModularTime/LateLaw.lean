import ModularTime.LateSeparate

noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology


/-- Finite positive laws on the physical upper half of the band. -/
def InHalf (μ : Measure ℝ) := ∀ᵐ x ∂μ, x ∈ halfBand

def spread (u : SeqR) := (volume.restrict (Ioc (1/2:ℝ) 1)).withDensity
  (fun x => ENNReal.ofReal (2*density u x))

def trial (a : ℝ) (u : SeqR) :=
  ENNReal.ofReal (1/(4*(ratio a u+1))) •
    (ENNReal.ofReal (ratio a u) • Measure.dirac (1:ℝ) + spread u)

def level (a : ℝ) (u : SeqR) := ratio a u/(ratio a u + 1)
def guaranteed (a : ℝ) (u : SeqR) := (1-level a u)/2

variable {u z : SeqR} {a : ℝ} {μ : Measure ℝ}

theorem InHalf.band (h : InHalf μ) : InBand μ :=
  h.mono fun _ u => ⟨le_trans (by norm_num) u.1,u.2⟩

theorem InHalf.int [IsFiniteMeasure μ] (h : InHalf μ) {f : ℝ → ℝ} (g : Continuous f) :
    Integrable f μ := by
  obtain ⟨M,m⟩ := (show IsCompact halfBand from isCompact_Icc).exists_bound_of_continuousOn
    g.continuousOn
  exact Integrable.of_bound g.aestronglyMeasurable M (h.mono m)

theorem spread_ok (h : Summable u) : IsFiniteMeasure (spread u) :=
  isFiniteMeasure_withDensity_ofReal
    (f := fun x => 2*density u x)
    ((continuous_const.mul (density_cont h)).integrableOn_Ioc.hasFiniteIntegral)

theorem spread_support (u : SeqR) : InHalf (spread u) := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x e
  exact ⟨e.1.le,e.2⟩

theorem spread_eq (h : Ball u (1/32)) (f : ℝ → ℝ) :
    ∫ x, f x ∂spread u = mean (fun x => density u x*f x) := by
  rw [spread,integral_withDensity_eq_integral_toReal_smul
    (continuous_const.mul (density_cont h.sum)).measurable.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have m (x : ℝ) := ENNReal.toReal_ofReal
    (show 0 ≤ 2*density u x from mul_nonneg (by norm_num) (density_pos h x).le)
  simp_rw [m,smul_eq_mul,mul_assoc]
  rw [integral_const_mul,mean,intervalIntegral.integral_of_le half_le]

theorem point_support (v : ℝ) : InHalf (ENNReal.ofReal v • Measure.dirac (1:ℝ)) := by
  apply Measure.ae_smul_measure
  rw [ae_dirac_eq]
  exact show (1:ℝ) ∈ halfBand from ⟨half_le,le_rfl⟩

theorem scale_finite (r : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    IsFiniteMeasure (ENNReal.ofReal r • ν) := by
  constructor
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem trial_finite (a : ℝ) (h : Summable u) : IsFiniteMeasure (trial a u) := by
  haveI := spread_ok h
  haveI := scale_finite (ratio a u) (Measure.dirac (1:ℝ))
  exact scale_finite _ _

theorem trial_support (a : ℝ) (u : SeqR) : InHalf (trial a u) :=
  Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨point_support _,spread_support _⟩) _

theorem trial_eq (p : Small a) (h : Ball u (1/32)) {f : ℝ → ℝ} (g : Continuous f) :
    ∫ x, f x ∂trial a u =
      (ratio a u*f 1 + mean (fun x => density u x*f x))/(4*(ratio a u+1)) := by
  haveI := spread_ok h.sum
  haveI := scale_finite (ratio a u) (Measure.dirac (1:ℝ))
  have r : 0 ≤ ratio a u := by linarith [p.ratio_min h]
  rw [trial,integral_smul_measure,integral_add_measure
    ((point_support (ratio a u)).int g) ((spread_support u).int g),integral_smul_measure,integral_dirac,
    spread_eq h, ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal r,smul_eq_mul,
    smul_eq_mul]
  ring

theorem trial_mass (p : Small a) (h : Ball u (1/32)) :
    (trial a u).real univ = 1/4 := by
  have z := trial_eq p h (continuous_const (y := (1:ℝ)))
  simp only [integral_const,smul_eq_mul,mul_one,density_mean h.sum] at z
  have r : 0 < ratio a u + 1 := by linarith [p.ratio_min h]
  rw [z]
  field_simp


theorem trial_echo (p : Small a) (h : Ball u (1/32)) (t : ℝ) :
    echo (trial a u) t = play a u t / (4*(ratio a u+1)) := by
  have z := trial_eq p h (tone_cont t)
  rw [tone_one] at z
  exact z

theorem Balanced.envelope (h : Balanced a u z) (p : Small a) (t : ℝ) (g : a ≤ t) :
    echo (trial a u) t ≤ level a u/4 := by
  have r : 0 < ratio a u+1 := by linarith [p.ratio_min h.radius]
  rw [trial_echo p h.radius,level]
  field_simp
  linarith [h.every t g]

end ModularTime.Alarm


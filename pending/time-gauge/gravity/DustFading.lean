import DustCyclicity
import DustInterval
import DustReadings

/-!
# Late-time loss of overlap for the Lebesgue completion

It suffices to integrate the constant wave against itself and use
cyclicity. This stronger conclusion is specialized to Lebesgue measure.
-/

noncomputable section
namespace DustEnergy.Band
open MeasureTheory Filter Relational
open scoped Topology InnerProductSpace

variable (B : Band)

/-- All transition amplitudes vanish at large absolute time. -/
def Decays : Prop := ∀ g f : B.Space,
    Tendsto (fun t => ⟪g, B.evolve t f⟫_ℂ) (cocompact ℝ) (𝓝 0)

theorem decays_iff : B.Decays ↔ B.seed ∈ B.fading B.seed :=
  ⟨fun h => h B.seed B.seed, B.fade_of_seed⟩

theorem seed_integral (t : ℝ) :
    ⟪B.seed, B.evolve t B.seed⟫_ℂ =
      ∫ x, Complex.exp ((-Complex.I * (t : ℂ)) * ((x : ℝ) : ℂ)) ∂B.μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [B.evolve_ae t B.seed, B.seed_ae] with x h i
  rw [h, i, RCLike.inner_apply]
  simp only [map_one, mul_one, Complex.ofReal_mul, mul_assoc]

theorem seed_lebesgue (a b : ℝ) (hab : a < b) (hb : b < 0) (t : ℝ) :
    let L := lebesgue a b hab hb
    ⟪L.seed, L.evolve t L.seed⟫_ℂ = bandIntegral a b t := by
  dsimp only
  rw [seed_integral, bandIntegral, intervalIntegral.integral_of_le hab.le,
    ← integral_Icc_eq_integral_Ioc]
  exact integral_subtype_comap (μ := volume) (s := Set.Icc a b) measurableSet_Icc
    (fun x => Complex.exp ((-Complex.I * (t : ℂ)) * (x : ℂ)))

theorem lebesgue_decays (a b : ℝ) (hab : a < b) (hb : b < 0) :
    (lebesgue a b hab hb).Decays := by
  rw [decays_iff]
  exact (bandIntegral_limit a b).congr fun t => (seed_lebesgue a b hab hb t).symm

theorem late_probability (h : B.Decays) (test f : B.Space) :
    Tendsto (fun t => B.probability test (B.evolve t f)) (cocompact ℝ) (𝓝 0) := by
  simp only [probability, project_born]
  simp only [ray_swap _ test]
  simp only [ray, B.evolve_norm]
  simpa only [norm_zero, zero_pow two_ne_zero, zero_div] using
    ((h test f).norm.pow 2).div_const ((‖test‖ * ‖f‖) ^ 2)

/-- Even a sequence of approximate projective returns is impossible. -/
theorem no_late_returns (h : B.Decays) (f : B.Space) (t : ℕ → ℝ)
    (ht : Tendsto (fun n => |t n|) atTop atTop) :
    ¬ Tendsto (fun n => B.probability f (B.evolve (t n) f)) atTop (𝓝 1) := by
  have ht' : Tendsto t atTop (cocompact ℝ) := by
    rw [cocompact_eq_atBot_atTop, ← comap_abs_atTop, tendsto_comap_iff]
    exact ht
  exact fun e => zero_ne_one (tendsto_nhds_unique ((B.late_probability h f f).comp ht') e)

#print axioms decays_iff
#print axioms seed_integral
#print axioms seed_lebesgue
#print axioms lebesgue_decays
#print axioms late_probability
#print axioms no_late_returns
end DustEnergy.Band

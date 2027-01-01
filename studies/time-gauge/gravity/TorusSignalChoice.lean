import TorusSignalShear
import TorusSignalTwo

/-! # Fixed input and output across small positive Planck constants -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Signal
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window symbol energy)
variable {s c a : ℝ} {u : Atlas s c} (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)
  (ha : Window u a) (j : Site)

theorem triple_entry (g : Fin 5) {m : ℝ} (hm : 0 < m) :
    realEntry g j false (energy (dial b m) ρ ha s) = Triple.witness g j (symbol b ρ ha m s) := by
  change score g j (energy (dial b m) ρ ha s) true false = _
  rw [score,state,state,TorusAtlas.Clip.energy_eq _ _ _ (center_inside ha),TorusAtlas.Clip.op,
    physical_matrix,Triple.matrix_re _ _ (TorusAtlas.Clip.symbol_measurable _ _ _ (center_inside ha) _)
      (TorusAtlas.Clip.global_bound _ _ _ (center_inside ha) _),dial_unit b hm]
  rfl

theorem limits (g : Fin 5) : ∃ r : Bool → ℝ,
    r true - r false = coefficient b ρ j u g / 2 ∧
    ∀ t : Bool, Tendsto (fun m => realEntry g j t (energy (dial b m) ρ ha s) / m^3) (𝓝[>] 0)
      (𝓝 (r t)) := by
  obtain ⟨z,hz⟩ : ∃ z : ℝ, Tendsto
      (fun m => realEntry g j false (energy (dial b m) ρ ha s) / m^3) (𝓝[>] 0) (𝓝 z) := by
    refine ⟨_,(Triple.integral_limit (TorusAtlas.Clip.Pressure.panel b ρ ha g j)).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with m hm
    exact congrArg (· / m^3) (triple_entry b ρ ha j g hm).symm
  refine ⟨fun t => if t then z + coefficient b ρ j u g/2 else z,by simp,?_⟩
  rintro (_|_)
  · exact hz
  refine (hz.add ((read_limit b ρ ha j g).div_const 2)).congr (fun m => ?_)
  rw [div_right_comm (read g j _) (m^3) 2,← add_div,← difference]
  ring

/-- The lower bound is uniform in polarization and site after division by the
    calibrated amplitude. The allowed range of m can depend on the site. -/
theorem choice :
    ∃ (g : Fin 5) (t : Bool) (L : ℝ), amplitude b ρ s j / 24 < |L| ∧
      Tendsto (fun m => realEntry g j t (energy (dial b m) ρ ha s) / m^3) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨g,hg⟩ := large b ρ j u
  obtain ⟨r,hr,hl⟩ := limits b ρ ha j g
  obtain ⟨t,ht⟩ : ∃ t : Bool, amplitude b ρ s j / 24 < |r t| := by
    by_contra! h
    have h₀ := abs_le.mp (h false)
    have h₁ := abs_le.mp (h true)
    rcases le_total 0 (coefficient b ρ j u g) with he|he
    · rw [abs_of_nonneg he] at hg; linarith
    · rw [abs_of_nonpos he] at hg; linarith
  exact ⟨g,t,r t,ht,hl t⟩

#print axioms limits
#print axioms choice
end ADM.Quantum.AntiWick.Infinite.Signal

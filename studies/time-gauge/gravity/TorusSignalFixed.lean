import TorusSignalOriented

/-! # One fixed physical matrix transition survives the continuum limit -/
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

/-- One choice of shear, one choice between vacuum and balanced input,
and one orientation of the input vector work at all sufficiently small m.
No detector or input depends on m. The rate convention refers to log scale. -/
theorem fixed :
    ∃ (g : Fin 5) (t flip : Bool) (ε : ℝ), 0 < ε ∧ ∀ m ∈ Ioo (0:ℝ) ε,
      let z := ⟪left g j t,energy (dial b m) ρ ha s (aligned g j t flip)⟫_ℂ
      reserve b ρ s j * m^3 < z.re ∧
      |(-4/c)| * reserve b ρ s j * m <
        TorusAtlas.Clip.rate (dial b m) c * (orientation c * z).im := by
  obtain ⟨g,t,flip,L,hL,h⟩ := aligned_limit b ρ ha j
  obtain ⟨ε,hε,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h.eventually (lt_mem_nhds hL))
  refine ⟨g,t,flip,ε,hε,?_⟩
  intro m hm z
  have hz : reserve b ρ s j * m^3 < z.re := (lt_div_iff₀ (pow_pos hm.1 3)).mp (he hm)
  refine ⟨hz,?_⟩
  rw [orientation_slope b c z hm.1,lt_div_iff₀ (pow_pos hm.1 2)]
  have hc := abs_pos.mpr (div_ne_zero (show (-4:ℝ) ≠ 0 by norm_num) u.branch)
  convert mul_lt_mul_of_pos_left hz hc using 1
  ring

#print axioms fixed
end ADM.Quantum.AntiWick.Infinite.Signal

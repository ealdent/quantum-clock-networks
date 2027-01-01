import TorusSectorBand

/-! # The radial mixture retains the same bounded observations -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Sector
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open MeasureTheory Charge
open TorusAtlas.Clip.Defect (Escaped limitFilter Concentrated large_sections small_h)
open TorusQuantum (Mode)
variable {K : Set Labels} {ψ : ℝ → ↥neutral} {x : ↥neutral} {h C B : ℝ}

variable {ι : Type} [Fintype ι] (F : ι → AllMode)

variable (g : Band ι) {ε d : ℝ}

def conditional (h : ℝ) (μ : AllOcc) :=
  ∫ z, g.f (rad F (Real.sqrt h • z)) * Charge.density μ z ∂law AllMode

theorem conditional_integrable (h : ℝ) (μ : AllOcc) :
    Integrable (fun z => g.f (rad F (Real.sqrt h • z)) * Charge.density μ z) (law AllMode) :=
  integrable_test (scaled_measurable (g.read F).cont.measurable h)
    (scaled_bound (g.read F).bounded.choose_spec h) μ

theorem radial_hasSum (h : ℝ) (x : ↥neutral) :
    HasSum (fun μ => ‖x.val μ‖^2 * conditional F g h μ) (husimi x h (g.read F).f) := by
  obtain ⟨M,hb⟩ := (g.read F).bounded
  have hi (w : AllMode → ℝ) : Invariant w (scaled (g.read F).f h) := by
    intro t z
    have e : Real.sqrt h • turn w t z = turn w t (Real.sqrt h • z) := by
      funext i
      simp only [Pi.smul_apply,turn,mul_smul_comm]
    simp only [scaled,e,Band.read,rad_turn]
  have hs := radial_mixture (scaled_measurable (g.read F).cont.measurable h)
    (scaled_bound hb h) hi x.val
  rw [diagonal,Complex.ofReal_re] at hs
  exact hs

theorem variation (he : 0 < ε) (hd : 0 < d)
    (hu : ∀ z w, dist z w < d → |g.f z - g.f w| ≤ ε + (excess ι B).f z)
    (hh : 0 ≤ h) (μ : AllOcc) (z : Labels) :
    |g.f (rad F (Real.sqrt h • z)) - g.f (root F h μ)| ≤
    ε + (excess ι B).f (rad F (Real.sqrt h • z)) + (h/d^2) * totalNoise F μ z := by
  let r := rad F (Real.sqrt h • z)
  let p := root F h μ
  have hn := total_nn F μ z
  by_cases ht : h * totalNoise F μ z < d^2
  · exact (hu _ _ (near_root F hh μ z hd ht)).trans (le_add_of_nonneg_right (by positivity))
  have h1 : 1 ≤ (h/d^2) * totalNoise F μ z := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
    exact le_of_not_gt ht
  have h2 : |g.f r - g.f p| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [(g.range r).1,(g.range r).2,(g.range p).1,(g.range p).2]
  exact h2.trans (h1.trans (le_add_of_nonneg_left
    (add_nonneg he.le ((excess ι B).range r).1)))

#print axioms conditional_integrable
#print axioms radial_hasSum
#print axioms variation

end ADM.Quantum.AntiWick.Infinite.Packet.Sector

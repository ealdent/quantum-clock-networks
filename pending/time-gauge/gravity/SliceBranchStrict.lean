import SliceBranchStrictRadial
import SliceBranchMeterBase

/-! # No nonzero neutral vector saturates the two-launch meter -/
noncomputable section
namespace ADM.Slice.Branch
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace
open Quantum
open Quantum.AntiWick.Infinite
open Quantum.AntiWick.Infinite.Packet (Labels)
open Quantum.Osgood (shearX shearP)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1250000

/-- A single shear disk suffices for a two-sided gap of at least 1/4,
independently of the momentum flag and the values of all spectators. -/
theorem meter_disk (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ p₁ p₂ : ℝ, ∀ z : Labels, ‖z (.inl j)‖ < r →
      |((detector a ρ j p₁ p₂).dilate (Real.sqrt h)).value z| + 1/4 ≤ 1 := by
  let F : ℂ → ℝ := fun v => a⁻¹ * shearX ρ (Real.sqrt h • v)
  have hc : Continuous F := by unfold F; fun_prop
  have ht : ∀ᶠ v in 𝓝 (0:ℂ), |F v| < 1/2 :=
    (hc.abs.continuousAt.eventually (gt_mem_nhds (by simp [F])))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨r,hr,?_⟩
  intro p₁ p₂ z hz
  have hm : |F (z (.inl j))| < 1/2 := hs (by simpa [Metric.mem_ball] using hz)
  obtain ⟨hl,hu⟩ := abs_lt.mp hm
  let y := Real.sqrt h • z
  have he : output a ρ j y = F (z (.inl j)) := by
    change max (-1) (min 1 (F (z (.inl j)))) = _
    rw [min_eq_right (by linarith only [hu]),max_eq_right (by linarith only [hl])]
  change |flag p₁ p₂ (shearP ρ (y (.inl j))) / 2 + output a ρ j y / 2| + 1/4 ≤ 1
  obtain ⟨h₁,h₂⟩ := abs_le.mp (flag_bound p₁ p₂ (shearP ρ (y (.inl j))))
  rw [he,← le_sub_iff_add_le,abs_le]
  constructor <;> linarith only [h₁,h₂,hl,hu]

/-- This is pointwise strictness, without a uniform gap on the unit sphere. -/
theorem meter_strict (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (p₁ p₂ h : ℝ)
    {v : ↥neutral} (hv : v ≠ 0) :
    |(⟪v,meter a ρ j p₁ p₂ h v⟫_ℂ).re| < ‖v‖^2 := by
  let G := (detector a ρ j p₁ p₂).dilate (Real.sqrt h)
  obtain ⟨r,hr,he⟩ := meter_disk a ρ j h
  have hv' : v.val ≠ 0 := fun hz => hv (Subtype.ext hz)
  exact Strict.strict_of_disk G.measurable G.bounded (.inl j) hr
    (show (0:ℝ) < 1/4 by norm_num) (he p₁ p₂) hv'

#print axioms meter_disk
#print axioms meter_strict
end ADM.Slice.Branch

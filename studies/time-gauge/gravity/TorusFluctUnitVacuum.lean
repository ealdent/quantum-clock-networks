import TorusFluctUnitEnergy
import TorusFluctEnergy

/-! # The physical vacuum readout on the exact clock path, for every shear -/

noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick (Fock basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space vacuum)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Noise (linearPrice evolved_load)

variable {s c A : ℝ} {u : Atlas s c}

/-- No residual hypothesis is imposed on the trajectory. The propagated
vacuum energy estimate supplies the required small spectral cost. -/
theorem vacuum_shear_approx (window : Window u A) (β : ScaleTT.Frame)
    (hw : ∀ i, β.width i = 1) (ρ : TorusQuantum.Width) (j : Fin 5) :
    Approx (linearPrice c s ρ) A (vacuumEntries j (atPlanck β) ρ window) := by
  obtain ⟨B,_,he⟩ := evolved_load window ρ
  refine vacuumEntries_of_load (B:=B) j le_rfl (atPlanck_limit β) ?_
  filter_upwards [(atPlanck_limit β).eventually (gt_mem_nhds zero_lt_one)] with h hh t ht
  have hu : (atPlanck β h).unit ≤ 1 :=
    le_of_sq_le_sq (by rw [one_pow]; exact hh.le) zero_le_one
  have hq : (atPlanck β h).hbar ^ ((9:ℝ)/10) = (atPlanck β h).unit ^ ((9:ℝ)/5) := by
    rw [ScaleTT.Frame.hbar,← Real.rpow_natCast_mul (atPlanck β h).positive.le]
    norm_num
  rw [hq]
  exact he (atPlanck β h) (by rw [atPlanck_width]; exact hw) hu t ht

/-- All five fixed self-adjoint readouts work on the same explicit time
interval and at the same sufficiently small Planck parameters. -/
theorem vacuum_shear_separation (window : Window u A) (β : ScaleTT.Frame)
    (hw : ∀ i, β.width i = 1) (ρ : TorusQuantum.Width) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ j : Fin 5, ∀ t₁ t₂ : ℝ,
      |t₁| ≤ clockRadius (linearPrice c s ρ) A →
      |t₂| ≤ clockRadius (linearPrice c s ρ) A →
      |linearPrice c s ρ| * b 0 / 2 * |t₂ - t₁| ≤
      |expect (shearReadout j) (clockU (atPlanck β h) ρ window t₂ vacuum) -
        expect (shearReadout j) (clockU (atPlanck β h) ρ window t₁ vacuum)| := by
  apply eventually_all.mpr
  intro j
  have hm := (vacuum_shear_approx window β hw ρ j).separation_on (shear_gain_ne_zero u.branch s ρ)
  filter_upwards [hm] with h hh t₁ t₂ h₁ h₂
  rw [shearReadout_expect,shearReadout_expect]
  exact hh t₁ t₂ h₁ h₂

/-- A physical expectation separates every pair of times in one nontrivial
interval with a positive lower Lipschitz constant independent of h. -/
theorem vacuum_shear_clock (window : Window u A) (β : ScaleTT.Frame)
    (hw : ∀ i, β.width i = 1) (ρ : TorusQuantum.Width) :
    ∃ τ Γ : ℝ, 0 < τ ∧ τ ≤ A ∧ 0 < Γ ∧
      (∀ j : Fin 5, IsSelfAdjoint (shearReadout j) ∧ ‖shearReadout j‖ = 1 / 2) ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ j : Fin 5, ∀ t₁ t₂ : ℝ, |t₁| ≤ τ → |t₂| ≤ τ →
        Γ * |t₂ - t₁| ≤
        |expect (shearReadout j) (clockU (atPlanck β h) ρ window t₂ vacuum) -
          expect (shearReadout j) (clockU (atPlanck β h) ρ window t₁ vacuum)| :=
  ⟨clockRadius (linearPrice c s ρ) A, |linearPrice c s ρ| * b 0 / 2,
    clockRadius_pos _ window.pos,clockRadius_le _ _,
    half_pos (mul_pos (abs_pos.mpr (shear_gain_ne_zero u.branch s ρ)) (b_pos 0)),
    fun j => ⟨shearReadout_selfAdjoint j,shearReadout_norm j⟩,
    vacuum_shear_separation window β hw ρ⟩

#print axioms vacuum_shear_approx
#print axioms vacuum_shear_separation
#print axioms vacuum_shear_clock

end ADM.Quantum.Osgood.Fluct

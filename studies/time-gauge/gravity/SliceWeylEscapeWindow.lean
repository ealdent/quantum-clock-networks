import SliceWeylEscapeBeat

/-! # Uniform approximation controls the finite-window phase test. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal.Fock.Escape
open WaveSharp (phase phase_norm phase_add phase_neg)
open Quantum.AntiWick.Infinite (neutral)
open MeasureTheory
open scoped InnerProduct Real
variable {a E T b : ℝ} {μ ν : Occ} {v w : Space}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200

def energyMass (v : Space) (μ : Occ) := ‖incl v μ‖ ^ 2

theorem mass_sum (v : Space) : HasSum (energyMass v) (‖v‖^2) := by
  simpa [energyMass] using lp.hasSum_norm (p:=2) (by norm_num) (incl v)

theorem mass_nonneg (v : Space) (μ : Occ) : 0 ≤ energyMass v μ := sq_nonneg _

theorem coeff_le (v : Space) (μ : Occ) : ‖incl v μ‖ ≤ ‖v‖ := by
  simpa only [LinearIsometry.norm_map] using lp.norm_apply_le_norm (by norm_num) (incl v) μ

theorem support (hv : toAmbient v ∈ neutral) (hn : incl v μ ≠ 0) :
    ¬ HasZero μ ∧ charge μ = 0 := by
  refine ⟨fun h => hn (v.property μ h),?_⟩
  by_contra hm
  obtain ⟨d,hd⟩ := WaveSharp.Particles.flip_axis hm
  have he := space_entry d (incl v) μ
  rw [← spatial_apply,(ambient_neutral_iff v).mp hv d,hd] at he
  exact hn (by linear_combination (1/2:ℂ) * he)

def defect (v : Space) (z : ℝ → ℂ) (t : ℝ) : Space :=
  flow t v - (z t) • v

theorem entry (v : Space) (z : ℝ → ℂ) (t : ℝ) (μ : Occ) :
    incl (defect v z t) μ = (phase (-(total μ * t)) - z t) * incl v μ := by
  rw [defect,map_sub,map_smul,flow_apply,lp.coeFn_sub,lp.coeFn_smul,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,evolution_coeff,sub_mul]

def tone (E t : ℝ) := phase (-(E*t))

theorem entry_norm (v : Space) (E t : ℝ) (μ : Occ) :
    energyMass (defect v (tone E) t) μ = separation (total μ-E) t * energyMass v μ := by
  rw [energyMass,entry,tone,norm_mul,mul_pow,phase_dist]
  rfl

theorem window_le (v : Space) (hT : 0 < T)
    (h : ∀ t ∈ Icc (0:ℝ) T, ‖defect v (tone E) t‖ ≤ b) (s : Finset Occ) :
    ∑ μ ∈ s, trial T (total μ-E) * energyMass v μ ≤ T * b^2 := by
  let f (μ : Occ) (t : ℝ) := separation (total μ-E) t * energyMass v μ
  have hc (μ : Occ) : Continuous (f μ) := by unfold f separation; fun_prop
  have hm (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) : ∑ μ ∈ s, f μ t ≤ b^2 := by
    simp only [f,← entry_norm]
    have hw := mass_sum (defect v (tone E) t)
    exact (hw.summable.sum_le_tsum s (fun μ _ => mass_nonneg _ μ)).trans
      (le_trans hw.tsum_eq.le (pow_le_pow_left₀ (norm_nonneg _) (h t ht) 2))
  have g := intervalIntegral.integral_mono_on (μ:=volume) hT.le
    ((continuous_finset_sum s (fun μ _ => hc μ)).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) hm
  rw [intervalIntegral.integral_finset_sum (f:=f) (fun μ _ => (hc μ).intervalIntegrable _ _),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at g
  simpa only [f,intervalIntegral.integral_mul_const,trial] using g
#print axioms mass_sum
#print axioms mass_nonneg
#print axioms coeff_le
#print axioms support
#print axioms entry
#print axioms entry_norm
#print axioms window_le

end Tidal.Fock.Escape

end ADM.Slice

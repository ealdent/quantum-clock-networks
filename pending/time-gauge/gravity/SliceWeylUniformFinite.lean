import SliceWeylUniformDisk
import SliceWeylCorrect

/-! # Finite spectral inputs suffice for testing the full space. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal.Fock.Thermal
open WaveSharp (phase phase_norm phase_add phase_neg)
open Quantum.AntiWick.Infinite (neutral)
open scoped InnerProduct Real
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200
open WaveSharp (Momentum)

/-- Vectors with some finite energy cutoff, allowed to depend on the vector. -/
def finiteEnergy : Submodule ℂ Space where
  carrier := {v | ∃ B : ℝ, ∀ μ, B < total μ → incl v μ = 0}
  zero_mem' := ⟨0,fun _ _ => by rw [map_zero,lp.coeFn_zero,Pi.zero_apply]⟩
  add_mem' := by
    rintro x y ⟨B,hB⟩ ⟨C,hC⟩
    refine ⟨max B C,fun μ hm => ?_⟩
    rw [map_add,lp.coeFn_add,Pi.add_apply,hB μ ((le_max_left _ _).trans_lt hm),
      hC μ ((le_max_right _ _).trans_lt hm),add_zero]
  smul_mem' := by
    rintro a x ⟨B,hB⟩
    refine ⟨B,fun μ hm => ?_⟩
    rw [map_smul,lp.coeFn_smul,Pi.smul_apply,hB μ hm,smul_zero]

theorem atom_finite (μ : Occ) (hm : ¬HasZero μ) : Line.atom μ hm ∈ finiteEnergy := by
  refine ⟨total μ,fun ν hν => ?_⟩
  have hn : ν ≠ μ := by rintro rfl; exact lt_irrefl _ hν
  exact (WaveSharp.Particles.ket_coeff μ ν).trans (if_neg hn)

theorem atom_finite_band {v : Space} (hv : v ∈ finiteEnergy) :
    ∃ B : ℝ, Reserve.supported (Reserve.band B) v := by
  obtain ⟨B,hB⟩ := hv
  exact ⟨B,Reserve.band_iff.mpr fun μ h => le_of_not_gt (fun he => h (hB μ he))⟩

#print axioms atom_finite
#print axioms atom_finite_band

end Tidal.Fock.Thermal

end ADM.Slice

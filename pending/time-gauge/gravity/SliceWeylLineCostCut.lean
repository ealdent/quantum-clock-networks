import SliceWeylLineVanish
import SliceWeylLow

/-! # Orthogonal low-energy truncation and its exact squared error -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Line.Cost
open Filter MeasureTheory WaveSharp
open Quantum.AntiWick.Infinite (neutral)
open scoped Real Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000

abbrev window (B : ℝ) : Finset Occ := (Low.finite B).toFinset

def low (B : ℝ) (x : Space) : Space := ∑ μ ∈ window B, component x μ

theorem low_entry (B : ℝ) (x : Space) (μ : Occ) :
    incl (low B x) μ = if μ ∈ window B then incl x μ else 0 := by
  simp only [low,map_sum,lp.coeFn_sum,Finset.sum_apply,component_entry]
  simp

theorem comp_norm (x : Space) (μ : Occ) : ‖component x μ‖ ≤ ‖x‖ := by
  rw [← incl.norm_map (component x μ),← incl.norm_map x]
  change ‖lp.single (E:=fun _ : Occ => ℂ) 2 μ (incl x μ)‖ ≤ _
  rw [lp.norm_single (by norm_num : (0:ENNReal)<2)]
  exact lp.norm_apply_le_norm (by norm_num) _ _

theorem low_mass (B : ℝ) (x : Space) : ‖low B x‖^2 = Low.weight B x := by
  have hs : HasSum (fun μ => ‖incl (low B x) μ‖^2) (‖low B x‖^2) := by
    simpa only [incl.norm_map] using Particles.mass_sum (incl (low B x))
  apply hs.unique
  have he : Low.weight B x = ∑ μ ∈ window B, ‖incl (low B x) μ‖^2 :=
    Finset.sum_congr rfl fun μ hμ => by rw [low_entry,if_pos hμ]
  rw [he]
  exact hasSum_sum_of_ne_finset_zero fun μ hμ => by
    rw [low_entry,if_neg hμ,norm_zero,zero_pow (by decide : 2 ≠ 0)]

theorem residual_sq (B : ℝ) (x : Space) :
    ‖x-low B x‖^2 = ‖x‖^2 - Low.weight B x := by
  have hs (v : Space) : HasSum (fun μ => ‖incl v μ‖^2) (‖v‖^2) := by
    simpa only [incl.norm_map] using Particles.mass_sum (incl v)
  rw [← low_mass]
  refine (hs _).unique (((hs x).sub (hs (low B x))).congr_fun fun μ => ?_)
  rw [map_sub,lp.coeFn_sub,Pi.sub_apply,low_entry]
  split <;> simp

theorem low_norm (B : ℝ) (x : Space) : ‖low B x‖ ≤ ‖x‖ := by
  have he := residual_sq B x
  rw [← low_mass] at he
  nlinarith [sq_nonneg ‖x-low B x‖, norm_nonneg x, norm_nonneg (low B x)]

#print axioms comp_norm
#print axioms low_mass
#print axioms residual_sq
#print axioms low_norm
end ADM.Slice.Tidal.Fock.Line.Cost

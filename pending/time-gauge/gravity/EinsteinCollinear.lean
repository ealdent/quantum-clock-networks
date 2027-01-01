import EinsteinCollinearInstant

/-! # The spatial TT cubic and the physical vacuum

At every finite site cutoff the repeated-ray coefficients vanish, each
remaining support is counted once, and the vacuum image is orthogonal
to the vacuum. Its instantaneous norm diverges even after an arbitrary
scalar subtraction. See EinsteinCollinear.md for the scope. -/
noncomputable section
namespace ADM.Quantum.EinsteinVertex
open TorusSpace Filter Finset LatticeTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

namespace Collinear

open HJ.Flow.DeSitter.Torus
open TensorForm (Ray forward_ne Forward)
open HJ.TensorCubic (planeMode V signs forcing forcing_eq V_phase)
open ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace

variable (e : Catalog) (c t : ℝ)

theorem ground_perp (W : Ordered e → ℂ) (s : Finset Site) :
    ⟪response e c t W s,(state e c t).val⟫_ℂ = 0 := by
  rw [response_eq,Submodule.coe_sum,sum_inner]
  refine sum_eq_zero fun g _ => ?_
  rw [Burst.term,Submodule.coe_smul,Submodule.coe_sub,inner_smul_left,inner_sub_left,
    Triad.excited_val,Triad.opposite_val,state_val,LinearIsometryEquiv.inner_map_map,
    LinearIsometryEquiv.inner_map_map,← Occupation.zero]
  have hp : g.val.pattern e ≠ 0 := by
    intro h
    have t := g.val.pattern_i e
    rw [h] at t
    exact (by decide : ((0,0):ℕ × ℕ) ≠ (1,0)) t
  have hn : g.val.reverse e ≠ 0 := by
    intro h
    have t := g.val.reverse_at e (g.val.i e)
    rw [h,g.val.pattern_i] at t
    exact (by decide : ((0,0):ℕ × ℕ) ≠ Prod.swap (1,0)) t
  rw [Occupation.orthonormal.2 hp,Occupation.orthonormal.2 hn,sub_zero,mul_zero]

theorem counterterm_sq (W : Ordered e → ℂ) (s : Finset Site) (b : ℂ) :
    ‖response e c t W s - b • (state e c t).val‖^2 =
      ‖response e c t W s‖^2 + ‖b‖^2 := by
  have hu : ‖(state e c t).val‖ = 1 := HJ.Flow.DeSitter.Torus.unit e c t
  rw [norm_sub_sq (𝕜 := ℂ),inner_smul_right,ground_perp,mul_zero,norm_smul,hu,mul_one]
  simp

theorem counterterm_diverges (b : Finset Site → ℂ) :
    Tendsto (fun s => ‖response e c t 1 s - b s • (state e c t).val‖) atTop atTop := by
  refine tendsto_atTop_mono (fun s => ?_) (instant_diverges e c t)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [counterterm_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Even prescribing just the positive orientation of each circular
triple is inconsistent with membership in the physical Hilbert space. -/
theorem instant_no_vector :
    ¬∃ z : fixed e, ∀ g : Ordered e,
      ⟪g.val.excited e c t,z⟫_ℂ = transition e c t 1 g := by
  rintro ⟨z,hz⟩
  have h := (Burst.necessary e c t (transition e c t 1) hz).1
  have lim := (response_limit_iff e c t (s := id) tendsto_id 1
    (Burst.synth e c t (transition e c t 1)).val).mpr ⟨h,rfl⟩
  exact not_tendsto_atTop_of_tendsto_nhds lim.norm (instant_diverges e c t)

#print axioms ground_perp
#print axioms counterterm_sq
#print axioms counterterm_diverges
#print axioms instant_no_vector
#print axioms kernel_zero
#print axioms vertex_two
#print axioms vertex_ordered
#print axioms cubic_quadrature
#print axioms packet_limit
#print axioms first_contraction
#print axioms response_limit_iff
end Collinear
end ADM.Quantum.EinsteinVertex

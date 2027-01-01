import SplitPathDistance

/-! # Compact uniformity for fixed ordered paths -/
noncomputable section
namespace ADM.Split.Finite
open SplitWick TorusSpace Filter Finset
open SplitWick.Wave.Cube (Frequency)
open SplitADM (Slot normal)
open Moment (CellPoly speed variance)
open scoped InnerProductSpace Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

open SplitLimit


theorem path_uniform (p : List (R × ℝ)) {K : Set Space} (hK : IsCompact K) :
    TendstoUniformlyOn (fun j x => ‖pathOp p j x - D (effective p) j 1 x‖)
      (fun _ => 0) atTop K := by
  refine Recovery.uniform_of_moving hK continuous_const ?_
  intro k hk u x hu
  have he := tendsto_iff_norm_sub_tendsto_zero.mp hu
  have hh := (he.add ((path_limit p x).comp hk)).add he
  rw [zero_add,zero_add] at hh
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hh
  simp only [Function.comp_apply,←dist_eq_norm]
  refine (dist_triangle4 _ (pathOp p (k j) x) (D (effective p) (k j) 1 x) _).trans_eq ?_
  rw [D_dist,dist_comm x (u j),dist_eq_norm,←map_sub,path_norm,←dist_eq_norm]

theorem path_matrix_uniform (p : List (R × ℝ)) {K : Set (Space × Space)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun j (z : Space × Space) => ⟪z.1,pathOp p j z.2⟫_ℂ)
      (fun z => (Real.exp (-variance (effective p) / 2) : ℂ) * ⟪z.1,z.2⟫_ℂ) atTop K := by
  refine Recovery.uniform_of_moving hK (by fun_prop) ?_
  intro k hk u x hu
  have h₁ := tendsto_iff_norm_sub_tendsto_zero.mp hu.fst_nhds
  have h₂ := tendsto_iff_norm_sub_tendsto_zero.mp hu.snd_nhds
  have hh := (h₁.mul hu.snd_nhds.norm).add (h₂.const_mul ‖x.1‖)
  rw [zero_mul,mul_zero,zero_add] at hh
  have hd : Tendsto (fun j => ⟪(u j).1,pathOp p (k j) (u j).2⟫_ℂ -
      ⟪x.1,pathOp p (k j) x.2⟫_ℂ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hh
    refine (norm_sub_le_norm_sub_add_norm_sub _ ⟪x.1,pathOp p (k j) (u j).2⟫_ℂ _).trans ?_
    rw [←inner_sub_left,←inner_sub_right,←map_sub]
    exact add_le_add ((norm_inner_le_norm _ _).trans_eq (by rw [path_norm]))
      ((norm_inner_le_norm _ _).trans_eq (by rw [path_norm]))
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using
    hd.add ((path_matrix p x.1 x.2).comp hk)

#print axioms path_uniform
#print axioms path_matrix_uniform
end ADM.Split.Finite

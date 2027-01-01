import SliceContinuousApproxBase

/-! # A single net converging on every continuous scalar symbol -/
noncomputable section
namespace ADM.Slice.ContinuousMeter
open Pair Cone Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]

namespace Mesh
open scoped Classical

variable {b : Mesh Ω} {S : Finset C(Ω,ℝ)} {δ : ℝ}

def interpolate (b : Mesh Ω) (u : C(Ω,ℝ)) : C(Ω,ℝ) :=
  ∑ i : ↥b.sites, u i.val • b.weight i

omit [CompactSpace Ω] in
theorem total_apply (b : Mesh Ω) (ξ : Ω) : ∑ i, b.weight i ξ = 1 := by
  rw [← ContinuousMap.sum_apply,b.total,ContinuousMap.one_apply]

omit [CompactSpace Ω] in
theorem nonempty (b : Mesh Ω) (ω : Ω) : Nonempty ↥b.sites := by
  by_contra! h
  have ht := b.total_apply ω
  simp at ht

theorem Fine.bound (hb : b.Fine S δ) (hd : 0 ≤ δ) {u : C(Ω,ℝ)} (hu : u ∈ S) :
    ‖b.interpolate u - u‖ ≤ δ := by
  refine (ContinuousMap.norm_le _ hd).mpr fun ξ => ?_
  have hsum (c : ℝ) : ∑ i, c * b.weight i ξ = c := by
    rw [← Finset.mul_sum,b.total_apply,mul_one]
  have hdiff : (b.interpolate u - u) ξ =
      ∑ i, (u i.val - u ξ) * b.weight i ξ := by
    simp only [interpolate,ContinuousMap.sub_apply,ContinuousMap.sum_apply,
      ContinuousMap.smul_apply,smul_eq_mul,sub_mul,Finset.sum_sub_distrib,hsum]
  rw [hdiff,Real.norm_eq_abs]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  conv_rhs => rw [← hsum δ]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_of_nonneg (b.nonneg i ξ)]
  by_cases hi : b.weight i ξ = 0
  · simp [hi]
  · exact mul_le_mul_of_nonneg_right (hb u hu i ξ hi) (b.nonneg i ξ)

/-- Index by a finite list of desired symbols and an accuracy level.
This works without norm separability of the continuous functions. -/
abbrev Stage (Ω : Type) [TopologicalSpace Ω] := Finset C(Ω,ℝ) × ℕ

def refineAt (j : Stage Ω) : Mesh Ω :=
  (exists_fine j.1 (show 0 < 1 / ((j.2:ℝ)+1) by positivity)).choose

theorem refineAt_fine (j : Stage Ω) :
    (refineAt j).Fine j.1 (1 / ((j.2:ℝ)+1)) :=
  (exists_fine j.1 (show 0 < 1 / ((j.2:ℝ)+1) by positivity)).choose_spec

theorem tendsto_interpolate (u : C(Ω,ℝ)) :
    Tendsto (fun j : Stage Ω => (refineAt j).interpolate u) atTop (𝓝 u) := by
  have hs : Tendsto (fun j : Stage Ω => j.2) atTop atTop :=
    tendsto_atTop.mpr fun n => (eventually_ge_atTop ((∅,n) : Stage Ω)).mono fun _ he => he.2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ (tendsto_one_div_add_atTop_nhds_zero_nat.comp hs)
  filter_upwards [eventually_ge_atTop (({u},0) : Stage Ω)] with j hj
  exact (refineAt_fine j).bound (by positivity) (hj.1 (Finset.mem_singleton_self u))

#print axioms Fine.bound
#print axioms tendsto_interpolate
end Mesh
end ADM.Slice.ContinuousMeter

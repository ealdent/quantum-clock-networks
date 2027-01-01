import SliceContinuousApproxNet

/-! # Simultaneous norm convergence of the finite operator-valued samples -/
noncomputable section
namespace ADM.Slice.ContinuousMeter
open Pair Cone Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

namespace Mesh
open scoped Classical

variable (b : Mesh Ω) (D : Readout Ω E)

def effect (i : ↥b.sites) : Op E := D.avg (b.weight i)

theorem effect_self (i : ↥b.sites) : IsSelfAdjoint (b.effect D i) :=
  D.self _

theorem effect_pos (i : ↥b.sites) (v : E) : 0 ≤ (⟪v,b.effect D i v⟫_ℂ).re :=
  D.pos _ (b.nonneg i) v

theorem effect_total : ∑ i, b.effect D i = 1 := by
  unfold effect
  rw [← map_sum,b.total,D.one]

def sample (u : C(Ω,ℝ)) : Op E :=
  Cone.weighted Finset.univ (b.effect D) (fun i => u i.val)

theorem sample_eq (u : C(Ω,ℝ)) : b.sample D u = D.avg (b.interpolate u) := by
  simp only [sample,Cone.weighted,effect,interpolate,map_sum,map_smul,Complex.coe_smul]

theorem sample_bound {S : Finset C(Ω,ℝ)} {δ : ℝ} (hb : b.Fine S δ) (hd : 0 ≤ δ)
    {u : C(Ω,ℝ)} (hu : u ∈ S) : ‖b.sample D u - D.avg u‖ ≤ ‖D.avg‖ * δ := by
  rw [sample_eq,← map_sub]
  exact (D.avg.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb.bound hd hu) (norm_nonneg _))

theorem sample_limit (u : C(Ω,ℝ)) :
    Tendsto (fun j : Stage Ω => (refineAt j).sample D u) atTop (𝓝 (D.avg u)) := by
  simp_rw [sample_eq]
  exact (D.avg.continuous.tendsto _).comp (tendsto_interpolate u)

def defect (u v : C(Ω,ℝ)) : Op E :=
  b.sample D (u*v) - b.sample D u * b.sample D v

theorem defect_limit (u v : C(Ω,ℝ)) :
    Tendsto (fun j : Stage Ω => (refineAt j).defect D u v) atTop (𝓝 (D.defect u v)) :=
  (sample_limit D (u*v)).sub ((sample_limit D u).mul (sample_limit D v))

#print axioms effect_total
#print axioms sample_bound
#print axioms sample_limit
#print axioms defect_limit
end Mesh
end ADM.Slice.ContinuousMeter

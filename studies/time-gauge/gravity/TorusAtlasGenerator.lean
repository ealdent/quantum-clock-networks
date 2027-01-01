import TorusAtlasLoss

/-! # Sharp obstruction for a momentum-rate realization in the input norm -/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom uniform)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
variable {s c t : ℝ} {d : State}

open LatticeAtlas (envelope_pos)

variable (u : Atlas s c)

/-- Even a local bound comparing only with the de Sitter state is impossible.
Only exact neutral data and one quadrature at each site are tested. -/
theorem Atlas.no_bounded_rate (V : State → Sequence) (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ᶠ d in 𝓝 ((s,0,0):State), Ball s u.t d →
      LatticeExact.Vacuum c (u.z d) (u.W d) →
      (∀ i : Site, coefficient (V d) (idx i 0) = u.force d (wave i 0)) ∧
      ‖V d - V (s,0,0)‖ ≤ C * ‖d - (s,0,0)‖) : False := by
  have h0 := u.near.self_of_nhds
  have e0 := (h.self_of_nhds h0 (u.at_rest h0)).1
  obtain ⟨d,i,hd,hb,hv,he⟩ := u.force_unbounded C hc h
  obtain ⟨e,hn⟩ := hd hb hv
  rw [← e i,← e0 i,coefficient,coefficient,← mul_sub,norm_mul,Real.norm_of_nonneg
    (envelope_pos _).le,mul_left_comm] at he
  have bound := (V d - V (s,0,0)).norm_coe_le_norm (idx i 0)
  rw [BoundedContinuousFunction.sub_apply] at bound
  exact he.not_ge (mul_le_mul_of_nonneg_left (bound.trans hn) (envelope_pos _).le)

/-- Hence there is no locally Lipschitz vector field on this Banach space
matching the Hamilton equations even just on the exact constraint set. -/
theorem Atlas.no_lipschitz (V : State → Sequence) {U : Set State}
    (hu : U ∈ 𝓝 ((s,0,0) : State)) {C : NNReal} (hV : LipschitzOnWith C V U)
    (h : ∀ᶠ d in 𝓝 ((s,0,0):State), Ball s u.t d →
      LatticeExact.Vacuum c (u.z d) (u.W d) →
      ∀ i : Site, coefficient (V d) (idx i 0) = u.force d (wave i 0)) : False := by
  refine u.no_bounded_rate V C C.property ?_
  filter_upwards [hu,h] with d hd he hb hv
  refine ⟨he hb hv,?_⟩
  simpa only [dist_eq_norm] using hV.dist_le_mul d hd _ (mem_of_mem_nhds hu)

#print axioms Atlas.no_bounded_rate
#print axioms Atlas.no_lipschitz
end ADM.Quantum.TorusAtlas

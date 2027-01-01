import SliceWeylFockBase

/-! # The vacuum two-point function and individual momentum coefficients -/

noncomputable section
namespace ADM.Slice.Tidal.Fock
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
open WaveSharp
open Scalar (omega)
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open Particles (trunc birth death vacuum_zero canonical adj field_limit)

private theorem from_ground (s : Finset Momentum) (a : Momentum → ℂ) :
    death s a vacuum = 0 := by
  simp only [death,LinearMap.sum_apply,LinearMap.smul_apply,vacuum,vacuum_zero,
    smul_zero,Finset.sum_const_zero]

private theorem pairing_trunc (s : Finset Momentum) (a b : Momentum → ℂ) :
    ⟪j (trunc s a vacuum),j (trunc s b vacuum)⟫_ℂ = ∑ k ∈ s, link a b k := by
  simp only [trunc,LinearMap.add_apply,from_ground,add_zero]
  rw [adj,← Module.End.mul_apply,canonical,LinearMap.add_apply,Module.End.mul_apply,from_ground,
    map_zero,zero_add,LinearMap.smul_apply,Module.End.one_apply,map_smul,inner_smul_right,
    inner_self_eq_norm_sq_to_K,vacuum_norm]
  simp

variable {a b : Mode → ℂ}

theorem vac_overlap (ha : Summable (fun k => ‖a k‖^2)) (hb : Summable (fun k => ‖b k‖^2)) :
    ⟪j (field a ha vacuum),j (field b hb vacuum)⟫_ℂ = ∑' k, conj (a k) * b k := by
  refine tendsto_nhds_unique ((field_limit (reindex_sum ha) vacuum).inner (𝕜:=ℂ)
    (field_limit (reindex_sum hb) vacuum)) ?_
  simp only [pairing_trunc]
  exact code.symm.hasSum_iff.mpr (overlap_sum ha hb).hasSum

theorem vacuum_two_point (ha : Summable (fun k => ‖a k‖^2)) (hb : Summable (fun k => ‖b k‖^2)) :
    ⟪j vacuum,j (field a ha (field b hb vacuum))⟫_ℂ = ∑' k, conj (a k) * b k := by
  rw [← field_sym ha,vac_overlap]

theorem vacuum_one_point (ha : Summable (fun k => ‖a k‖^2)) :
    ⟪j vacuum,j (field a ha vacuum)⟫_ℂ = 0 := by
  refine tendsto_nhds_unique ((tendsto_const_nhds (x:=j vacuum)).inner (𝕜:=ℂ)
    (field_limit (reindex_sum ha) vacuum)) ?_
  simp only [trunc,LinearMap.add_apply,from_ground,add_zero,← Particles.adj',
    map_zero,inner_zero_left]
  exact tendsto_const_nhds

theorem vacuum_coeff (ha : Summable (fun k => ‖a k‖^2)) (k : Mode) :
    j (field a ha vacuum) (code k ::ₘ 0) = a k := by
  rw [← Quantum.AntiWick.basis_left]
  refine tendsto_nhds_unique ((tendsto_const_nhds (x:=Quantum.AntiWick.basis Momentum
    (code k ::ₘ 0))).inner (𝕜:=ℂ) (field_limit (reindex_sum ha) vacuum)) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ({code k} : Finset Momentum)] with s hs
  rw [Quantum.AntiWick.basis_left,Particles.trunc_apply,lp.coeFn_sum,Finset.sum_apply]
  rw [Finset.sum_eq_single_of_mem (code k) (hs (by simp))]
  · rw [Particles.term,vacuum,vacuum_zero,map_zero,smul_zero,add_zero,lp.coeFn_smul,
      Pi.smul_apply,Particles.raise_apply,Multiset.count_cons_self,Multiset.erase_cons_head,
      Particles.vacuum,Particles.ket_coeff]
    simp [reindex]
  · intro l _ hl
    have he : l ∉ code k ::ₘ (0:Occ) := by simp [hl]
    rw [Particles.term,vacuum,vacuum_zero,map_zero,smul_zero,add_zero,lp.coeFn_smul,
      Pi.smul_apply,Particles.raise_apply,Multiset.count_eq_zero_of_notMem he,
      Particles.amp_zero,zero_mul,smul_zero]

#print axioms vac_overlap
#print axioms vacuum_two_point
#print axioms vacuum_one_point
#print axioms vacuum_coeff
end ADM.Slice.Tidal.Fock

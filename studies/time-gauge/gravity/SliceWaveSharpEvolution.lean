import SliceWaveSharpMeter

/-! # The bounded physical clock evolves under the same positive-energy flow -/
noncomputable section
namespace ADM.Slice.WaveSharp
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

namespace Bounded
open Particles (Occ H E j space time evolution rot project fixed ground vacuum)
open scoped InnerProduct
open ContinuousLinearMap

theorem adj_cov {E₁ E₂ : Type} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₁] [CompleteSpace E₂]
    (S : E₁ →ₗᵢ[ℂ] E₁) (T : E₂ →ₗᵢ[ℂ] E₂)
    (hs : Function.Surjective S) (A B : E₁ →L[ℂ] E₂) (h : ∀ x, T (A x) = B (S x)) (y : E₂) :
    S ((A†) y) = (B†) (T y) := by
  apply ext_inner_left ℂ
  intro z
  obtain ⟨x,rfl⟩ := hs z
  rw [S.inner_map_map,adjoint_inner_right,adjoint_inner_right,← h,T.inner_map_map]

theorem time_onto (s : ℝ) : Function.Surjective (time s) := by
  intro v
  refine ⟨time (-s) v,?_⟩
  change evolution s (evolution (-s) v) = v
  rw [← mul_apply,← Particles.law.add,add_neg_cancel,Particles.law.zero,one_apply]

theorem reduced_onto (s : ℝ) : Function.Surjective (reducedTime s) := by
  intro v
  refine ⟨reducedTime (-s) v,inc.injective ?_⟩
  change evolution s (evolution (-s) (inc v)) = inc v
  rw [← mul_apply,← Particles.law.add,add_neg_cancel,Particles.law.zero,one_apply]

theorem time_project (s : ℝ) (v : H) :
    project (time s v) = reducedTime s (project v) :=
  (adj_cov _ _ (reduced_onto s) inc.toContinuousLinearMap inc.toContinuousLinearMap
    (time_reduced s) v).symm

theorem time_up (r : ℝ) (v : E) :
    reducedTime (-r) (up v) = phase r • up (reducedTime (-r) v) := by
  apply inc.injective
  rw [map_smul,← time_reduced]
  have h := site_time r 0 v
  rw [freq_zero,one_mul] at h
  exact h

theorem time_down (r : ℝ) (v : E) :
    reducedTime (-r) ((up†) v) = conj (phase r) • (up†) (reducedTime (-r) v) := by
  have ht := adj_cov _ _ (reduced_onto (-r)) up (phase r • up) (time_up r) v
  rwa [map_smulₛₗ,smul_apply] at ht

theorem time_defect (r : ℝ) (v : E) :
    reducedTime (-r) (defect v) = defect (reducedTime (-r) v) := by
  rw [defect_eq,defect_eq,map_sub,time_up,time_down,map_smul,smul_smul,
    mul_comm (phase r),Complex.conj_mul',phase_norm]
  simp

theorem time_meter (r t : ℝ) (v : E) :
    reducedTime (-r) (meter t v) = meter (r+t) (reducedTime (-r) v) := by
  have he : zeroAmp (r+t) = zeroAmp t * phase r := by
    rw [zeroAmp,zeroAmp,phase_add]
    ring
  rw [meter,meter,add_apply,add_apply,smul_apply,smul_apply,smul_apply,smul_apply,
    map_add,map_smul,map_smul,time_up,time_down,smul_smul,smul_smul,he,map_mul]

def flow (s : ℝ) : Pair.Op E := (reducedTime s).toContinuousLinearMap

set_option maxHeartbeats 240000 in
theorem adapted : GroupLaw flow where
  joint := by
    have hi : Continuous (fun p : ℝ × E => (p.1,inc p.2)) :=
      continuous_fst.prodMk (inc.continuous.comp continuous_snd)
    have hj : Continuous (fun p : ℝ × H => time p.1 p.2) := Particles.law.joint
    have ht := hj.comp hi
    change Continuous (fun p : ℝ × E => time p.1 (inc p.2)) at ht
    have hmem (p : ℝ × E) : time p.1 (inc p.2) ∈ Particles.neutral :=
      (reducedTime p.1 p.2).property
    exact ht.subtype_mk hmem
  zero := by
    apply ContinuousLinearMap.ext
    intro v
    apply inc.injective
    change evolution 0 (inc v) = inc v
    rw [Particles.law.zero,one_apply]
  add t s := by
    apply ContinuousLinearMap.ext
    intro v
    apply inc.injective
    change evolution (t+s) (inc v) = evolution t (evolution s (inc v))
    rw [Particles.law.add,mul_apply]
  inner r v w := (reducedTime r).inner_map_map _ _

theorem reduced_nonnegative : GroupLaw.Lower flow 0 := by
  intro u
  have hd := ((inc.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt
    0 (GroupLaw.domain_deriv u)
  let w : ↥(GroupLaw.domain evolution) := ⟨inc u.val,_,hd⟩
  have h : GroupLaw.energy evolution w = inc (GroupLaw.energy flow u) := by
    rw [GroupLaw.energy_eq,GroupLaw.energy_eq,map_smul]
    exact congrArg (fun z : H => Complex.I • z) ((GroupLaw.domain_deriv w).unique hd)
  have hb := Particles.lower_energy w
  rw [zero_mul,h,show w.val = inc u.val from rfl,inc.inner_map_map] at hb
  rwa [zero_mul]

#print axioms time_meter
#print axioms adapted
#print axioms reduced_nonnegative
end Bounded
end ADM.Slice.WaveSharp

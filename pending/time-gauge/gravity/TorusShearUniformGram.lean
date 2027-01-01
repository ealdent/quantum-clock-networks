import TorusShearUniformOrientation

/-! # Radiation-independent overlap for every carrier occupation, without a cutoff -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open Fock (WaveMode)
open Fock.Lift (Reserve)
open Readout (pointer)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500

variable {s c a T ε p h t d δ : ℝ} {u : Atlas s c} {j : Fin 5}
  {Γ : ℝ → ℝ → TorusAtlas.State} {ρ : TorusQuantum.Width} {β : ScaleTT.Frame}
  {E : Fock.Lift.Scheme} {J : Reserve E} {R : ℕ} {w : Window u a}
  {K : Set Fock.Space} {M : ℕ → Marks}

namespace Counter
open ADM.Slice.Kick (pulse pulse_norm)
open AntiWick.Infinite (vacuum vacuum_unit)
open Spectator (twist leaves twist_pulse twist_inner twist_vacuum)
open Regraph (branchKet_orth)
variable {q : ℝ}

private theorem gram_ket (J : Reserve E) (R : ℕ) (a : ℝ) (ρ : TorusQuantum.Width)
    (j : Fin 5) (h p q : ℝ) (μ ν : Multiset WaveMode) :
    ⟪pre J R a ρ j p h (waveBasis μ),pre J R a ρ j q h (waveBasis ν)⟫_ℂ =
    ⟪waveBasis μ,waveBasis ν⟫_ℂ * ⟪pulse a ρ j h p vacuum,pulse a ρ j h q vacuum⟫_ℂ := by
  classical
  rw [orthonormal_iff_ite.mp waveBasis.orthonormal]
  by_cases he : μ = ν
  · subst ν
    rw [if_pos rfl,one_mul,waveBasis_apply,pre_apply,pre_apply,physical_ket]
    have hj : Sum.inl j ∉ occupation J R μ := by
      intro hj
      obtain ⟨_,_,_,e⟩ := occupation_inside J R μ (Finset.Subset.refl _) _ hj
      cases e
    let r : Fluct.Rest (Sum.inl j) := ⟨occupation J R μ,hj⟩
    let D := twist r (occupation_charge J R μ)
    have hv (z : ℝ) : D.op (pulse a ρ j h z vacuum) =
        pulse a ρ j h z (AntiWick.Infinite.ket (occupation J R μ) (occupation_charge J R μ)) := by
      rw [← ContinuousLinearMap.mul_apply,(twist_pulse _ (leaves r _) a ρ h z).eq,
        ContinuousLinearMap.mul_apply,twist_vacuum]
    rw [← hv p,← hv q,twist_inner]
  · rw [if_neg he,zero_mul]
    exact branchKet_orth J R a ρ j p q h he

/-- The kick Gram kernel factors exactly. Radiation cannot make the two
opposite launches more distinguishable in this encoding. -/
theorem pre_gram (J : Reserve E) (R : ℕ) (a : ℝ) (ρ : TorusQuantum.Width)
    (j : Fin 5) (h p q : ℝ) (x y : Fock.Space) :
    ⟪pre J R a ρ j p h x,pre J R a ρ j q h y⟫_ℂ =
    ⟪x,y⟫_ℂ * ⟪pulse a ρ j h p vacuum,pulse a ρ j h q vacuum⟫_ℂ := by
  have hx := (pre J R a ρ j p h).continuous.continuousAt.tendsto.comp (carrierCut_tendsto x)
  have hy := (pre J R a ρ j q h).continuous.continuousAt.tendsto.comp (carrierCut_tendsto y)
  refine tendsto_nhds_unique (hx.inner (𝕜:=ℂ) hy) ?_
  refine (((carrierCut_tendsto x).inner (𝕜:=ℂ) (carrierCut_tendsto y)).mul_const
    ⟪pulse a ρ j h p vacuum,pulse a ρ j h q vacuum⟫_ℂ).congr' ?_
  filter_upwards with L
  simp only [Function.comp_apply,carrierCut_apply,map_sum,map_smul,sum_inner,inner_sum,
    inner_smul_left,inner_smul_right,gram_ket,Finset.sum_mul,mul_assoc]

theorem launch_distance (J : Reserve E) (R : ℕ) (a : ℝ) (ρ : TorusQuantum.Width)
    (j : Fin 5) (h p q : ℝ) {x : Fock.Space} (hx : ‖x‖ = 1) :
    ‖pre J R a ρ j p h x - pre J R a ρ j q h x‖ =
    ‖pulse a ρ j h p vacuum - pulse a ρ j h q vacuum‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq (𝕜:=ℂ),norm_sub_sq (𝕜:=ℂ),LinearIsometry.norm_map,LinearIsometry.norm_map,
    hx,pulse_norm,pulse_norm,vacuum_unit,pre_gram,inner_self_eq_norm_sq_to_K,hx]
  norm_num

#print axioms pre_gram
#print axioms launch_distance
end Counter
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate

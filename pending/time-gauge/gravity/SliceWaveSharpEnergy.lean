import SliceWaveSharpCovariant
import SliceFormBase

/-! # Nonnegative energy on the maximal strong derivative domain -/
noncomputable section
namespace ADM.Slice.WaveSharp
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open Quantum.AntiWick (Fock basis basis_left)
namespace Particles

def evolution (s : ℝ) : Pair.Op H := (time s).toContinuousLinearMap

theorem evolution_coeff (t : ℝ) (v : H) (μ : Occ) :
    evolution t v μ = phase (-(total μ * t)) * v μ := rfl

theorem jointly {ι : Type} [TopologicalSpace ι] {U : ι → H →ₗᵢ[ℂ] H}
    (h : ∀ v : H, Continuous fun d => U d v) :
    Continuous (fun p : ι × H => U p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have hd : Tendsto (fun q : ι × H => ‖q.2-p.2‖) (𝓝 p) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp continuous_snd.continuousAt
  have hv : Tendsto (fun q : ι × H => ‖U q.1 p.2 - U p.1 p.2‖) (𝓝 p) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp ((h _).comp continuous_fst).continuousAt
  have hb := hd.add hv
  rw [add_zero] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun q => norm_nonneg _)
  intro q
  have hq := norm_sub_le_norm_sub_add_norm_sub (U q.1 q.2) (U q.1 p.2) (U p.1 p.2)
  rw [← map_sub,LinearIsometry.norm_map] at hq
  exact hq

theorem law : GroupLaw evolution where
  joint := jointly (U:=time) (rot_continuous timePhase (by intro μ; unfold timePhase; fun_prop))
  zero := by
    apply ContinuousLinearMap.ext
    intro v
    change rot (timePhase 0) v = v
    rw [show timePhase 0 = 0 by funext μ; simp [timePhase],rot_zero]
  add t s := by
    apply ContinuousLinearMap.ext
    intro v
    change rot (timePhase (t+s)) v = rot (timePhase t) (rot (timePhase s) v)
    rw [← rot_add,show timePhase (t+s) = timePhase t + timePhase s by
      funext μ; rw [timePhase,Pi.add_apply,timePhase,timePhase]; ring]
  inner t x y := (time t).inner_map_map x y

theorem energy_coeff (v : ↥(GroupLaw.domain evolution)) (μ : Occ) :
    GroupLaw.energy evolution v μ = (total μ:ℂ) * v.val μ := by
  have h := (hasDerivAt_const (0:ℝ) (basis Momentum μ)).inner ℂ (GroupLaw.domain_deriv v)
  simp only [basis_left,inner_zero_left,add_zero,evolution_coeff] at h
  have h' := (((((hasDerivAt_id' (0:ℝ)).const_mul (total μ)).neg.ofReal_comp).mul_const
    Complex.I).cexp).mul_const (v.val μ)
  have he := h.unique h'
  change GroupLaw.velocity evolution v μ = _ at he
  simp only [Pi.neg_apply,mul_zero,neg_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,
    mul_one,Complex.ofReal_neg] at he
  rw [GroupLaw.energy_eq,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,he]
  linear_combination -(total μ:ℂ) * v.val μ * Complex.I_mul_I

theorem energy_sum (x : ↥(GroupLaw.domain evolution)) :
    HasSum (fun μ => total μ * ‖x.val μ‖^2) (⟪x.val,GroupLaw.energy evolution x⟫_ℂ).re := by
  have h := (lp.hasSum_inner (𝕜:=ℂ) x.val (GroupLaw.energy evolution x)).mapL Complex.reCLM
  refine h.congr_fun fun μ => ?_
  rw [energy_coeff,RCLike.inner_apply,mul_assoc,mul_comm (x.val μ),Complex.conj_mul',
    ← Complex.ofReal_pow,← Complex.ofReal_mul]
  rfl

theorem lower_energy : GroupLaw.Lower evolution 0 := by
  intro x
  rw [zero_mul]
  exact (energy_sum x).nonneg (fun μ => mul_nonneg (total_nonneg μ) (sq_nonneg _))

theorem vacuum_fixed (s : ℝ) : evolution s (j vacuum) = j vacuum := by
  apply lp.ext
  funext μ
  rw [evolution_coeff,vacuum,ket_coeff]
  split
  · subst μ
    simp [total]
  · rw [mul_zero]

theorem total_ge {μ : Occ} (h : μ ≠ 0) : 1 ≤ total μ := by
  induction μ using Multiset.induction_on with
  | empty => exact (h rfl).elim
  | cons k μ _ =>
    rw [total_cons]
    exact (freq_ge k).trans (le_add_of_nonneg_right (total_nonneg μ))

theorem gap (x : ↥(GroupLaw.domain evolution)) (hx : ⟪j vacuum,x.val⟫_ℂ = 0) :
    ‖x.val‖^2 ≤ (⟪x.val,GroupLaw.energy evolution x⟫_ℂ).re := by
  have h0 : x.val 0 = 0 := (basis_left 0 x.val).symm.trans hx
  refine hasSum_le (fun μ => ?_) (mass_sum x.val) (energy_sum x)
  by_cases hm : μ = 0
  · rw [hm,h0]; simp
  exact le_mul_of_one_le_left (sq_nonneg _) (total_ge hm)

#print axioms gap
#print axioms law
#print axioms energy_coeff
#print axioms lower_energy
#print axioms vacuum_fixed
end Particles
end ADM.Slice.WaveSharp

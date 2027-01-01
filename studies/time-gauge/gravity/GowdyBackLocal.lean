import GowdyBackMonotone

/-! # A periodic vector with nonphysical local geometry

The zero mode and one real traveling pair already exhibit the distinction.
The terminal contradiction uses a genuine time derivative, so it concerns
the reconstructed primitive itself and not only its formal rate.
-/
noncomputable section
namespace ADM.Gowdy.Back
open MeasureTheory Set Filter
open scoped Interval Topology ContDiff
set_option maxHeartbeats 1000000

namespace Polynomial.Example
open MvPolynomial

abbrev indices := Index Unit
def K : Cutoff Unit where
  k _ := 1
  inj := fun _ _ _ => Subsingleton.elim _ _
  pos _ := zero_lt_one

abbrev B := K.frame
abbrev wave := B.packet q p
abbrev sine : indices := some ((),true)
abbrev cosine : indices := some ((),false)

theorem sin_square :
    R B (X sine * X sine) ≠ 0 := by
  rw [angular_apply,Fintype.sum_unique]
  simp only [K,Nat.cast_one,one_smul,show (default : Unit) = () from rfl,
    pderiv_mul,pderiv_X_of_ne (show sine ≠ cosine by decide),pderiv_X_self,
    one_mul,mul_one,zero_mul,mul_zero,add_zero,zero_sub]
  exact neg_ne_zero.mpr (mul_ne_zero (X_ne_zero _) (by
    rw [← two_mul]
    exact mul_ne_zero (by
      intro h
      have e := congrArg (aeval (fun _ : indices => (1:ℂ))) h
      norm_num at e) (X_ne_zero _)))

theorem initial_grad :
    wave.grad (1,0) = (Real.sqrt Real.pi)⁻¹ • q sine := by
  rw [wave,Frame.packet_grad,Frame.position_one,Frame.rotate_eq, Fintype.sum_option,
    Fintype.sum_prod_type,Fintype.sum_unique,Fintype.sum_bool]
  simp [B,K,Frame.basis,harmonic,Cutoff.frame,Cutoff.freq,Cutoff.swap,Cutoff.weight,
    Cutoff.partner,Cutoff.scale,Cutoff.phase,sine]

theorem initial_vel : wave.vel (1,0) 1 = 0 := by
  rw [wave,Frame.packet_vel _ _ _ zero_lt_one,Frame.velocity_one,
    Frame.series,LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun i _ => by
    rw [LinearMap.smul_apply,p_apply,pderiv_one,smul_zero,smul_zero]

theorem initial_rate :
    wave.rate (1,0) 1 = ((1:ℝ)/2) • ((Real.sqrt Real.pi)⁻¹ •
      ((Real.sqrt Real.pi)⁻¹ • (X sine * X sine : Domain indices))) := by
  rw [Packet.rate,LinearMap.smul_apply,LinearMap.add_apply,
    Module.End.mul_apply,initial_vel,map_zero,zero_add,initial_grad,
    smul_mul_assoc,mul_smul_comm,LinearMap.smul_apply,LinearMap.smul_apply,
    Module.End.mul_apply,q_apply,q_apply,mul_one]

theorem rate_not_physical : wave.rate (1,0) 1 ∉ physical B := by
  rw [kernel_iff,initial_rate,LinearMap.map_smul_of_tower,LinearMap.map_smul_of_tower,
    LinearMap.map_smul_of_tower]
  have h : (Real.sqrt Real.pi)⁻¹ ≠ 0 := by positivity
  exact smul_ne_zero (by norm_num) (smul_ne_zero h (smul_ne_zero h sin_square))

theorem local_not_physical :
    ∃ t : ℝ, 0 < t ∧ wave.gamma (t,0) 1 ∉ physical B := by
  by_contra! h
  apply rate_not_physical
  rw [kernel_iff]
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro L
  let F : Op indices →ₗ[ℝ] ℝ := L.comp (((R B).restrictScalars ℝ).comp onOne)
  have d := wave.gamma_t F (1,0) zero_lt_one
  have e : (fun u => F (wave.gamma (u,0))) =ᶠ[𝓝 (1:ℝ)] fun _ => (0:ℝ) := by
    filter_upwards [lt_mem_nhds zero_lt_one] with u hu
    change L (R B (wave.gamma (u,0) 1)) = 0
    rw [(kernel_iff B _).mp (h u hu),map_zero]
  exact d.unique ((hasDerivAt_const (1:ℝ) (0:ℝ)).congr_of_eventuallyEq e)

theorem periodic_but_not_invariant :
    ∃ t : ℝ, 0 < t ∧ Function.Periodic (fun x => wave.gamma (t,x) 1) period ∧
      wave.gamma (t,0) 1 ∉ physical B := by
  obtain ⟨t,ht,he⟩ := local_not_physical
  exact ⟨t,ht,(periodic_iff_physical B ht 1).mpr (one_physical B),he⟩

theorem mean_distinguishes {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hne : s ≠ t) (c : ℂ) :
    meanObservable B hs ⟨1,one_physical B⟩ - meanObservable B ht ⟨1,one_physical B⟩ ≠
      c • (⟨1,one_physical B⟩ : physical B) :=
  distinguish B ⟨sine,by simp [sine,B,K,Cutoff.frame,Cutoff.weight]⟩ hs ht hne c

#print axioms initial_rate
#print axioms rate_not_physical
#print axioms periodic_but_not_invariant
#print axioms mean_distinguishes
end Polynomial.Example
end ADM.Gowdy.Back

import GravRigCyclic

/-! # Exact null space of the averaged form on ADM polynomial tests -/

noncomputable section
namespace ADM.Quantum.GravJoint.Rig
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae weight amp amp_pos law_integrable law_integral)
open Conditional
open Gowdy.History
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2360

open GravStationary (Test physical theta canonical constraints)
variable (u : Interaction) (r : Stationary.Critical u) (k : ℝ)

/-- Cyclicity forces the averaged seed to be nonzero almost everywhere.
No special-function formula for its Mellin transform is required. -/
theorem seed_ae_ne : ∀ᵐ (z : ℝ) ∂μ, seed u r k z ≠ 0 := by
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp (eta_dense u r k (WJ 1))
  obtain ⟨g,_,hg⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hm (n : ℕ) : ∀ᵐ (z : ℝ) ∂μ, seed u r k z = 0 → f n z = 0 := by
    obtain ⟨q,hq⟩ := (cyclic u r k (f n)).mp (hf n)
    filter_upwards [hq] with z a
    intro b
    rw [a,b,mul_zero]
  filter_upwards [hg,ae_all_iff.mpr hm,WJ_ae 1] with z a b d
  intro e
  have h : Tendsto (fun n => f (g n) z) atTop (𝓝 0) :=
    tendsto_const_nhds.congr (fun n => (b (g n) e).symm)
  have h0 := tendsto_nhds_unique a h
  rw [d,eval_one] at h0
  exact one_ne_zero h0

theorem unique_amplitude {f g : ℂ[X]}
    (h : ∀ᵐ (z : ℝ) ∂μ, f.eval (z:ℂ) * seed u r k z = g.eval (z:ℂ) * seed u r k z) : f = g := by
  apply HalfFock.Dilation.WJ_inj
  apply Lp.ext
  filter_upwards [seed_ae_ne u r k,h,WJ_ae f,WJ_ae g] with z a b d e
  rw [d,e]
  exact mul_right_cancel₀ a b

/-- The null space consists exactly of the old constraints and the range
of the newly imposed constraint. These are algebraic submodule sums. -/
theorem eta_kernel :
    LinearMap.ker (eta u r k) = constraints u r ⊔ LinearMap.range (constraint u r k) := by
  apply le_antisymm
  · intro p hp
    obtain ⟨h,q,e,g⟩ := eta_normal_form u r k p
    have hq : q = 0 := by
      apply unique_amplitude u r k
      filter_upwards [g,Lp.coeFn_zero ℂ 2 μ] with z d b
      rw [← d,LinearMap.mem_ker.mp hp,b,Pi.zero_apply,eval_zero,zero_mul]
    refine Submodule.mem_sup.mpr ⟨p-constraint u r k h,?_,constraint u r k h,
      ⟨h,rfl⟩,sub_add_cancel p (constraint u r k h)⟩
    rw [GravStationary.in_constraints,GravStationary.universal_zero_iff]
    intro z
    refine (map_sub (physical u r z) p (constraint u r k h)).trans ?_
    rw [e,hq,eval_zero,map_zero,add_zero,sub_self]
  apply sup_le ((GravStationary.constraints_le _ _ _).mpr (eta_joint u r k))
  rintro _ ⟨p,rfl⟩
  exact eta_constraint _ _ _ p

theorem radical (p : Test u) :
    (∫ a : ℝ, ⟪packet u r p,action k a (packet u r p)⟫_ℂ) = 0 ↔
      p ∈ constraints u r ⊔ LinearMap.range (constraint u r k) := by
  rw [group_average,inner_self_eq_zero,← eta_kernel,LinearMap.mem_ker]

theorem eta_theta_seed_ne : eta u r k (theta u (canonical u 1)) ≠ 0 := by
  intro h
  have e : ∀ᵐ (z : ℝ) ∂μ, (X : ℂ[X]).eval (z:ℂ) * seed u r k z =
      (0 : ℂ[X]).eval (z:ℂ) * seed u r k z := by
    filter_upwards [eta_theta u r k (canonical u 1),Lp.coeFn_zero ℂ 2 μ] with z d b
    rw [h,b,Pi.zero_apply,Complex.ofReal_one,one_mul] at d
    rw [eval_X,eval_zero,zero_mul,seed,d]
  exact X_ne_zero (unique_amplitude u r k e)

/-- Changing the coupling changes the algebraic null space on the same
ADM packet tests. This includes comparison with the static choice. -/
theorem different_kernel {l : ℝ} (h : k ≠ l) :
    ¬ LinearMap.ker (eta u r k) ≤ LinearMap.ker (eta u r l) := by
  intro hin
  have e := LinearMap.mem_ker.mp (hin
    (LinearMap.mem_ker.mpr (eta_constraint u r k (canonical u 1))))
  have d := eta_constraint u r l (canonical u 1)
  rw [constraint_apply,map_add,map_smul] at e d
  have hz : ((k:ℂ) - l) • eta u r l (theta u (canonical u 1)) = 0 := by
    rw [sub_smul,sub_eq_zero]
    exact add_left_cancel (e.trans d.symm)
  have hne : (k:ℂ) - l ≠ 0 := sub_ne_zero.mpr (fun e => h (Complex.ofReal_injective e))
  exact eta_theta_seed_ne u r l ((smul_eq_zero.mp hz).resolve_left hne)

#print axioms seed_ae_ne
#print axioms unique_amplitude
#print axioms eta_kernel
#print axioms radical
#print axioms different_kernel
end ADM.Quantum.GravJoint.Rig

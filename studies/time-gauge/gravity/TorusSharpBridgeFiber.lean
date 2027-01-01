import TorusSharpBridgeGaussian

/-! # Transfer of the bounded approximation to the full neutral Hilbert space -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace Real
open AntiWick (Fock)
open AntiWick.Infinite (neutral physical_selfAdjoint)
open Osgood (Detector)
open NormalField (Op)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

variable {a b k h : ℝ} {i : Fin 5} {A : Detector} {L : Op D} {ha : 0 < a}


theorem one_bridge (ha : 0 < a) (hk : 0 < k) (v : Fock Unit) :
    ‖(Complex.ofReal (k/2)) • oneRead ha hk (resolution a k) v -
      oneMeter (half_pos ha) k v‖ ≤ 2*k*‖v‖ := by
  let n := resolution a k
  let U := oneRead ha hk n v
  let W := oneMeter (half_pos ha) k v
  have hp : ⇑(transform U) =ᵐ[volume] fun t =>
      Complex.ofReal ((polynomials ha hk n).eval (smear (meter a k) t)) * transform v t :=
    transform_polynomial _ _ _ _
  have hq : ⇑(transform W) =ᵐ[volume] fun t =>
      Complex.ofReal (smear (meter (a/2) k) t) * transform v t :=
    transform_quant_ae _ _ _
  change ‖(Complex.ofReal (k/2)) • U - W‖ ≤ 2*k*‖v‖
  rw [← transform.norm_map v,← transform.norm_map (_ - W),map_sub,map_smul]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (Complex.ofReal (k/2) • transform U) (transform W),
    Lp.coeFn_smul (Complex.ofReal (k/2)) (transform U),hp,hq] with t hs hm ht hw
  rw [hs,Pi.sub_apply,hm,Pi.smul_apply,ht,hw,smul_eq_mul,← mul_assoc,
    ← sub_mul,← Complex.ofReal_mul,← Complex.ofReal_sub,norm_mul,
    Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (decoded_smear ha hk t) (norm_nonneg _)

private theorem op_bound_of_fibers (V : Occ → Fock Unit →ₗᵢ[ℂ] ↥neutral)
    (hd : Dense ((Submodule.span ℂ (⋃ μ, Set.range (V μ))) : Set ↥neutral))
    (T : ↥neutral →L[ℂ] ↥neutral) (hs : IsSelfAdjoint T) {r : ℝ} (hr : 0 < r)
    (g : Fock Unit → Fock Unit)
    (ht : ∀ μ v, T (V μ v) = V μ (g v))
    (hc : ∀ v, ‖g v‖ ≤ r*‖v‖) :
    ‖T‖ ≤ r := by
  let B := ((r:ℂ)⁻¹) • T
  have hb : IsSelfAdjoint B :=
    IsSelfAdjoint.smul (show IsSelfAdjoint (r:ℂ)⁻¹ by simp [IsSelfAdjoint]) hs
  have he (x : ↥neutral) : ‖B x‖ ≤ ‖x‖ ↔ ‖T x‖ ≤ r*‖x‖ := by
    rw [show B x = ((r:ℂ)⁻¹) • T x from rfl,norm_smul,norm_inv,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact inv_mul_le_iff₀ hr
  refine T.opNorm_le_bound hr.le fun x => (he x).mp
    (contract_of_fibers V hd B hb ?_ ?_ x)
  · intro μ v
    refine ⟨((r:ℂ)⁻¹) • g v,?_⟩
    rw [map_smul,← ht]
    rfl
  · intro μ v
    rw [he,ht,LinearIsometry.norm_map,LinearIsometry.norm_map]
    exact hc v

/-- A tighter meter on the same oscillator fibers approximates a fixed
real-polynomial reading of the original detector, uniformly on the unit ball. -/
theorem Reading.bridge (R : Reading ha k i A L b) (hk : 0 < k)
    {B : Detector} {M : Op D} {r : ℝ}
    (S : Reading (half_pos ha) k i B M r) (he : S.sector = R.sector) :
    ‖sensor ha hk A (resolution a k) - B.act‖ ≤ 2*k := by
  have hb : IsSelfAdjoint B.act := physical_selfAdjoint _ _ _ B.invariant
  have hh : IsSelfAdjoint (sensor ha hk A (resolution a k) - B.act) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    have hs := (sensor_self ha hk A (resolution a k)).isSymmetric x y
    exact (inner_sub_left _ _ _).trans
      ((congrArg₂ (· - ·) hs (hb.isSymmetric x y)).trans (inner_sub_right _ _ _).symm)
  refine op_bound_of_fibers R.sector R.dense _ hh
    (by positivity : 0 < 2*k)
    (fun v => Complex.ofReal (k/2) • oneRead ha hk (resolution a k) v -
      oneMeter (half_pos ha) k v) ?_ (one_bridge ha hk)
  intro μ v
  have hg := S.maps μ v
  rw [he] at hg
  rw [ContinuousLinearMap.sub_apply,sensor,ContinuousLinearMap.smul_apply,
    R.intertwines,hg,map_sub,map_smul]

#print axioms one_bridge
#print axioms Reading.bridge
end ADM.Quantum.Sharp.Free

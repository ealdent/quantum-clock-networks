import SliceContinuousRealizationBase
import SliceDirectBracket
import SliceShift

/-! # The spectral readout of a continuous family on L²(ℝ) -/
noncomputable section
namespace ADM.Slice.ContinuousMeter
open Pair Filter Sample
open Sample.Binary (site)
open scoped Topology ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000
open MeasureTheory Shift Direct
namespace Realization
namespace Integral

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    {κ : ℝ → Ω} (hc : Continuous κ)

private theorem bound (f : C(Ω,ℝ)) (κ : ℝ → Ω) (r : ℝ) :
    |f (κ r)| ≤ ‖f‖ := by
  rw [← Real.norm_eq_abs]
  exact f.norm_coe_le_norm _

def op (f : C(Ω,ℝ)) : Op H :=
  Shift.meter (fun r => f (κ r)) (f.continuous.comp hc) ⟨‖f‖,bound f κ⟩

theorem op_ae (f : C(Ω,ℝ)) (ψ : H) :
    ⇑(op hc f ψ) =ᵐ[volume] fun r => (f (κ r) : ℂ) * ψ r :=
  Shift.meter_ae _ _ _ _

theorem op_mul (f g : C(Ω,ℝ)) : op hc (f*g) = op hc f * op hc g := by
  refine ContinuousLinearMap.ext fun ψ => Lp.ext ?_
  filter_upwards [op_ae hc (f*g) ψ,op_ae hc f (op hc g ψ),op_ae hc g ψ] with r hs hf hg
  rw [hs,ContinuousLinearMap.mul_apply,hf,hg,ContinuousMap.mul_apply,Complex.ofReal_mul,
    mul_assoc]

theorem op_self (f : C(Ω,ℝ)) : IsSelfAdjoint (op hc f) :=
  Shift.meter_selfAdjoint _ _ _

theorem op_pos (f : C(Ω,ℝ)) (hf : ∀ ξ, 0 ≤ f ξ) (ψ : H) :
    0 ≤ (⟪ψ,op hc f ψ⟫_ℂ).re := by
  let g : C(Ω,ℝ) := ⟨fun ξ => Real.sqrt (f ξ),by fun_prop⟩
  have he : f = g*g := by
    ext ξ
    exact (Real.mul_self_sqrt (hf ξ)).symm
  have hs : ⟪op hc g ψ,op hc g ψ⟫_ℂ = ⟪ψ,op hc g (op hc g ψ)⟫_ℂ := (op_self hc g).isSymmetric _ _
  rw [he,op_mul,ContinuousLinearMap.mul_apply,← hs]
  exact inner_self_nonneg (𝕜:=ℂ)

def avg : C(Ω,ℝ) →L[ℝ] Op H :=
  LinearMap.mkContinuous
    (show C(Ω,ℝ) →ₗ[ℝ] Op H from
      {toFun := op hc
       map_add' := by
        intro f g
        refine ContinuousLinearMap.ext fun ψ => Lp.ext ?_
        filter_upwards [op_ae hc (f+g) ψ,op_ae hc f ψ,op_ae hc g ψ,
          Lp.coeFn_add (op hc f ψ) (op hc g ψ)] with r hfg hf hg hs
        rw [hfg,ContinuousLinearMap.add_apply,hs,Pi.add_apply,hf,hg,ContinuousMap.add_apply,
          Complex.ofReal_add,add_mul]
       map_smul' := by
        intro c f
        refine ContinuousLinearMap.ext fun ψ => Lp.ext ?_
        filter_upwards [op_ae hc (c • f) ψ,op_ae hc f ψ,Lp.coeFn_smul c (op hc f ψ)]
          with r hs hf h
        rw [hs,RingHom.id_apply,ContinuousLinearMap.smul_apply,h,Pi.smul_apply,hf,
          ContinuousMap.smul_apply,smul_eq_mul,Complex.ofReal_mul,← Complex.coe_smul,
          smul_eq_mul,mul_assoc] }) 1 (by
    intro f
    rw [one_mul]
    exact Shift.meter_norm_le _ _ _ (bound f κ))

def readout : Readout Ω H where
  avg := avg hc
  self := op_self hc
  pos := op_pos hc
  one := by
    change op hc 1 = 1
    refine ContinuousLinearMap.ext fun ψ => Lp.ext ?_
    filter_upwards [op_ae hc 1 ψ] with r hr
    simpa using hr

theorem readout_ae (f : C(Ω,ℝ)) (ψ : H) :
    ⇑((readout hc).avg f ψ) =ᵐ[volume] fun r => (f (κ r) : ℂ) * ψ r :=
  op_ae hc f ψ

theorem readout_exact (f g : C(Ω,ℝ)) :
    (readout hc).avg (f*g) = (readout hc).avg f * (readout hc).avg g :=
  op_mul hc f g

#print axioms readout
#print axioms readout_exact
end Integral
end Realization
end ADM.Slice.ContinuousMeter

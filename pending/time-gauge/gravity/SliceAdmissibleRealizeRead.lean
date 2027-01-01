import SliceAdmissibleRealizeSign

/-! # A positive readout of both time orientations on the same Hilbert space -/
noncomputable section
namespace ADM.Slice.LocalAction.Realize

open Filter Set Pair MeasureTheory Direct
open ContinuousMeter (Readout Admissible Along SmoothFamily)
open ContinuousMeter.Realization.Integral
open Sample.Binary (site)
open Endpoint.TwoSite (Pulses probe periodic)
open scoped Topology ContDiff Classical
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

namespace Both
open Shift (H)
open scoped InnerProductSpace


variable {b : Bundle}

/-- Restrict a continuous reading to one sheet. -/
def side (b : Bundle) (i : Bool) : C(Label b,ℝ) →L[ℝ] C(Band b,ℝ) :=
  LinearMap.mkContinuous
    (show C(Label b,ℝ) →ₗ[ℝ] C(Band b,ℝ) from
      { toFun := fun f => ⟨fun ξ => f (i,ξ),f.continuous.comp
              (continuous_const.prodMk continuous_id)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }) 1 (by
    intro f
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun ξ => f.norm_coe_le_norm (i,ξ))

theorem side_apply (i : Bool) (f : C(Label b,ℝ)) (ξ : Band b) :
    side b i f ξ = f (i,ξ) := rfl

theorem left_commute (f : C(Band b,ℝ)) :
    Commute BinaryCell.P ((instrument b).avg f) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
  apply Lp.ext
  change ⇑(BinaryCell.P ((readout (index_cont b)).avg f x)) =ᵐ[volume]
    ⇑((readout (index_cont b)).avg f (BinaryCell.P x))
  filter_upwards [BinaryCell.gate.symbol ((readout (index_cont b)).avg f x),
    BinaryCell.gate.symbol x,readout_ae (index_cont b) f x,
    readout_ae (index_cont b) f (BinaryCell.P x)] with r h₁ h₂ h₃ h₄
  rw [h₁,h₃,h₄,h₂,mul_left_comm]

theorem right_commute (f : C(Band b,ℝ)) :
    Commute (1 - BinaryCell.P) ((instrument b).avg f) :=
  (Commute.one_left _).sub_left (left_commute f)

theorem right_idem : (1 - BinaryCell.P) * (1 - BinaryCell.P) = 1 - BinaryCell.P := by
  rw [mul_sub,mul_one,sub_mul,one_mul,BinaryCell.gate.idem,sub_self,sub_zero]

theorem right_self : IsSelfAdjoint (1-BinaryCell.P) := by
  rw [IsSelfAdjoint,star_sub,star_one,BinaryCell.gate.self.star_eq]

theorem part_pos {P : Op H} (hs : IsSelfAdjoint P) (he : P*P = P)
    (f : C(Band b,ℝ)) (hf : ∀ ξ, 0 ≤ f ξ) (hc : Commute P ((instrument b).avg f))
    (v : H) : 0 ≤ (⟪v,(P * (instrument b).avg f) v⟫_ℂ).re := by
  have h : P * (instrument b).avg f = P * ((instrument b).avg f * P) := by
    rw [←hc.eq,←mul_assoc,he]
  have hv (w : H) : ⟪v,P w⟫_ℂ = ⟪P v,w⟫_ℂ := (hs.isSymmetric v w).symm
  rw [h,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,hv]
  exact (instrument b).pos f hf (P v)

/-- Parameters are sampled by the same compact bundle as before. On one
half-line the normal is reversed. The metric and raised shift do not change. -/
def device (b : Bundle) : Readout (Label b) H where
  avg :=
    ((ContinuousLinearMap.mul ℝ (Op H)) BinaryCell.P).comp
      ((instrument b).avg.comp (side b true)) +
    ((ContinuousLinearMap.mul ℝ (Op H)) (1-BinaryCell.P)).comp
      ((instrument b).avg.comp (side b false))
  one := by
    change BinaryCell.P * (instrument b).avg 1 +
      (1-BinaryCell.P) * (instrument b).avg 1 = 1
    rw [(instrument b).one,mul_one,mul_one,←add_sub_assoc,add_sub_cancel_left]
  self f := by
    change IsSelfAdjoint (BinaryCell.P * (instrument b).avg (side b true f) +
      (1-BinaryCell.P) * (instrument b).avg (side b false f))
    rw [IsSelfAdjoint,star_add,star_mul,star_mul,BinaryCell.gate.self.star_eq,
      right_self.star_eq,((instrument b).self _).star_eq,((instrument b).self _).star_eq,
      (left_commute _).eq,(right_commute _).eq]
  pos f hf v := by
    change 0 ≤ (⟪v,(BinaryCell.P * (instrument b).avg (side b true f) +
      (1-BinaryCell.P) * (instrument b).avg (side b false f)) v⟫_ℂ).re
    rw [ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re]
    exact add_nonneg
      (part_pos BinaryCell.gate.self BinaryCell.gate.idem _ (fun ξ => hf (true,ξ))
        (left_commute _) v)
      (part_pos right_self right_idem _ (fun ξ => hf (false,ξ)) (right_commute _) v)

theorem device_apply (f : C(Label b,ℝ)) :
    (device b).avg f = BinaryCell.P * (instrument b).avg (side b true f) +
      (1-BinaryCell.P) * (instrument b).avg (side b false f) := rfl

theorem even_avg (f : C(Label b,ℝ)) (hs : side b false f = side b true f) :
    (device b).avg f = (instrument b).avg (side b true f) := by
  rw [device_apply,hs,←add_mul,←add_sub_assoc,add_sub_cancel_left,one_mul]

theorem odd_avg (f : C(Label b,ℝ)) (hs : side b false f = -side b true f) :
    (device b).avg f = sign * (instrument b).avg (side b true f) := by
  rw [device_apply,hs,map_neg,mul_neg,←sub_eq_add_neg,←sub_mul]
  rfl

def forget (f : C(Band b,ℝ)) : C(Label b,ℝ) :=
  ⟨fun ξ => f ξ.2,f.continuous.comp continuous_snd⟩

theorem forget_avg (f : C(Band b,ℝ)) :
    (device b).avg (forget f) = (instrument b).avg f :=
  even_avg _ rfl

def positiveTag (b : Bundle) : C(Label b,ℝ) :=
  ⟨fun ξ => if ξ.1 then 1 else 0,
    (continuous_of_discreteTopology (f:=fun i : Bool => if i then (1:ℝ) else 0)).comp
      continuous_fst⟩

theorem genuine (b : Bundle) :
    (device b).avg (positiveTag b) ≠ 0 ∧ (device b).avg (positiveTag b) ≠ 1 := by
  rw [device_apply]
  change BinaryCell.P * (instrument b).avg 1 + (1-BinaryCell.P) * (instrument b).avg 0 ≠ 0 ∧
    BinaryCell.P * (instrument b).avg 1 + (1-BinaryCell.P) * (instrument b).avg 0 ≠ 1
  rw [(instrument b).one,map_zero,mul_zero,add_zero,mul_one]
  exact BinaryCell.nontrivial

#print axioms device
#print axioms even_avg
#print axioms odd_avg
#print axioms forget_avg
#print axioms genuine

end Both
end ADM.Slice.LocalAction.Realize

import SliceContinuousRealizationDirectEval

/-! # A simultaneous direct-integral action and its exact bracket -/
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

variable (b : Bundle) (l : Cov) (h : ℝ)

abbrev unitOp := Direct.gen b h (regular_one site) (regular_zero site)
abbrev pulseOp := Direct.gen b h (reg l) (regular_zero site)
abbrev raisedOp := Direct.raised b h (regular_one site) (regular_zero site)
  (reg l) (regular_zero site)

theorem acts :
    Acts (frames b) (instrument b) l h 0 (full b site)
      (unitOp b h) (pulseOp b l h) (raisedOp b l h) where
  probe := mark_full b
  unit Ψ _ ha _ _ hd := by
    rw [Pi.zero_apply,ContinuousLinearMap.zero_apply,add_zero]
    exact gen_along h (regular_one site) (regular_zero site) Ψ (admissible_good ha) hd
  pulse Ψ _ ha _ _ hd :=
    gen_along h (reg l) (regular_zero site) Ψ (admissible_good ha) hd
  raised Ψ _ ha _ _ hd := raised_along h (regular_one site) (regular_zero site)
    (reg l) (regular_zero site) Ψ (admissible_good ha) hd

theorem exact_bracket :
    unitOp b h * pulseOp b l h - pulseOp b l h * unitOp b h = raisedOp b l h :=
  Direct.hypersurface b h (regular_one site) (regular_zero site) (reg l) (regular_zero site)

theorem instrument_mul (f g : C(Band b,ℝ)) :
    (instrument b).avg (f*g) = (instrument b).avg f * (instrument b).avg g :=
  readout_exact (index_cont b) f g

#print axioms acts
#print axioms exact_bracket
#print axioms instrument_mul
end Integral
end Realization
end ADM.Slice.ContinuousMeter

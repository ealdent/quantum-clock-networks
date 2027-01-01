import SplitTotalCompare
import SplitIID
import SplitKineticRow

/-! # Gaussian fluctuations of the original gravitational normal on fixed polynomial vectors -/
noncomputable section
namespace ADM.Split.Moment
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Cost
open SplitWick.Wave.Cube (Frequency side)
variable {n : ℕ}
open Grid (gram)
attribute [local irreducible] kinetic potential cell A

theorem site_limit (f : R) (k : ℕ) :
    Tendsto (siteMoment f k) atTop (𝓝 (IID.gaussian (variance f:ℂ) k)) := by
  obtain ⟨B,h⟩ := kinetic_row
  obtain ⟨M,hM,hm⟩ := sample_bound f
  have hδ := (tendsto_const_nhds (x:=M)).div_atTop root_top
  refine IID.tendsto_moment (ι:=fun j => Site (W.index j))
    (E:=fun j => Grid.Op (Site (W.index j)) Slot)
    (K:=fun j => K (W.index j)) (L:=fun _ => Cloud.test 1 1) (b:=weight f)
    (B:=B) (V:=(V:ℂ)) (D:=M^2) k (Eventually.of_forall fun j => h _ _) (by positivity)
    (Eventually.of_forall (weight_budget f hm)) hδ
    (Eventually.of_forall (weight_bound f hm)) ?_
  simp only [variance,Complex.ofReal_mul,weight_square]
  exact ((Complex.continuous_ofReal.tendsto _).comp (avg2_limit f)).const_mul _

theorem full_limit (f : R) (k : ℕ) (u v : CellPoly) :
    Tendsto (fun j => gram u (((A f j)^k) v)) atTop
      (𝓝 (IID.gaussian (variance f:ℂ) k * gram u v)) := by
  simpa only [sub_add_cancel,zero_add] using
    (transferred k f u v).add ((site_limit f k).mul_const (gram u v))

theorem normal_limit (f : R) (k : ℕ) (u v : CellPoly) :
    Tendsto (fun j => gram u (((Recovery.rescale speed (W.action (normal f)) j)^k) v)) atTop
      (𝓝 (IID.gaussian (variance f:ℂ) k * gram u v)) := by
  rw [←A_eq f]
  exact full_limit f k u v

#print axioms site_limit
#print axioms full_limit
#print axioms normal_limit

end ADM.Split.Moment

import LapseDressKinetic

/-! # The adapted reading is jointly measurable and has finite contact -/
noncomputable section
namespace ADM.LapseShell.Dressing
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Torus TorusSpace Phase Quantum Dual MeasureTheory Finset
open scoped Real
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

open Wheeler MovingGauge.Horizontal.Kinetic.Bounded

variable {B : L} {w : ℝ} (f : Law B w)
open MovingGauge.Horizontal.Kinetic
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {A D : Ω → R →ₗ[ℝ] ℝ}
  {d : Cap.Density Ω} {κ β : ℝ}
  {T : Ω → R} {l m : R} (P : Patch l m)

open Dual.Split
open One
open LocalHessian (Lattice)
variable {e : R} {r : ℝ} {k : Lattice} {q : Cap.Ensemble Ω}

open Cap (Cell sample)
def Sees (q : Cap.Ensemble Ω) (B : L) :=
  Measurable (fun y : Ω × Cell => atQ (q.metricAt y.1) (Cap.loc y.2) B)

variable (q) (hm : Sees q B)

theorem volume_meas : Sees q metric.v := by
  simpa only [Sees,atQ,AlgHom.comp_apply,read_v,Cap.sample] using q.meas

theorem scale_meas (hm : Sees q B) : Sees q (scale f) := by
  unfold Sees
  simp only [scale_value]
  exact (volume_meas q).div hm

def effective (hm : Sees q B) : Cap.Density Ω where
  v z x := atQ (q.metricAt z) (Cap.loc x) (scale f)
  measurable := scale_meas f q hm
  nn z := Eventually.of_forall fun x => ((scale_law f).pos (q.metricAt z) (Cap.loc x)).le

theorem weight_power (k : ℕ) : Sees q (metric.v^k) := by
  unfold Sees
  simp only [map_pow]
  exact (volume_meas q).pow_const k

theorem cap_value (z : Ω) (p : R) :
    One.field (effective f q hm) z p =
      region.calculus.value (q.metricAt z) (test f p) := by
  rw [read_test,← Cap.sample_avg]
  change (∫ x, sample p x * Cap.a ((effective f q hm).v z x) ∂Cap.ν) = _
  simp only [sample,map_mul,reading_eval,effective]

theorem cap_signal (z : Ω) (p : R) :
    Cap.smear (Cap.charge (effective f q hm) z) p =
      avg (p * gamma f (q.metricAt z)) := by
  rw [← Cap.sample_avg]
  change (∫ x, sample p x * Cap.c ((effective f q hm).v z x) ∂Cap.ν) = _
  simp only [sample,map_mul,map_pow,reading_eval,gamma,effective,Cap.c,atQ,AlgHom.comp_apply]

theorem smooth (z : Ω) (e : R) :
    One.SmoothAt (One.field (effective f q hm) z) e := by
  refine ⟨e * reading f (q.metricAt z),fun p => ?_⟩
  rw [cap_value,read_test,mul_assoc,mul_comm p]

omit [InnerProductSpace ℂ F] in
theorem charge_exact (x : Torus.State μ F) (l p : R) (κ : ℝ) :
    charge x (fun z => gamma f (q.metricAt z)) l (κ * (1+w)^2) p =
      One.contact (effective f q hm) x l (κ*(1+w)^2) p := by
  funext z
  rw [One.contact,charge,mass,cap_signal]

#print axioms volume_meas
#print axioms scale_meas
#print axioms weight_power
#print axioms cap_value
#print axioms cap_signal
#print axioms smooth
#print axioms charge_exact

end ADM.LapseShell.Dressing

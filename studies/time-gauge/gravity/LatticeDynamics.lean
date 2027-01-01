import LatticeChartFlow
import LatticeChartAnalytic
import LatticeChartOrigin
import LatticeCharacteristic

/-! # A geometric clock and the characteristic curves of constrained wave data -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced
open LatticeExact (Vacuum)
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 780000

variable {S : Finset Site} {s c : ℝ} (u : Chart S s c) {d : Input S}

/-- Read the log length from the metric at one arbitrary point, in the chosen TT gauge. -/
def scaleAt (x : Point) (q : Tensor R) := Real.log (eval x (pair delta q) / 3) / 2

theorem Chart.trace_metric (h : Inside s u.t d) :
    pair delta (u.q d) = Real.exp (2*d.1) • (3 : R) := by
  rw [u.physical_metric h,pair_rate,pair_add,delta_trace,(field_trig d.2.1).trace,add_zero]

theorem Chart.scale_read (h : Inside s u.t d) (x : Point) :
    scaleAt x (u.q d) = d.1 := by
  rw [scaleAt,u.trace_metric h,map_smul,map_ofNat,smul_eq_mul,mul_div_cancel_right₀ _ (by norm_num),
    Real.log_exp]
  ring

theorem shifted_scaleAt (x v : Point) (q : Tensor R) :
    scaleAt x (shifted v q) = scaleAt (x+v) q := by
  simp only [scaleAt,pair_delta,diag,shifted,map_sum,eval_translate]

theorem Chart.characteristic (h : Inside s u.t d) :
    IsCharacteristic u.reducedLiouville d (canonicalField (-4/c) u.H d) := by
  apply (u.characteristic_unit_iff h rfl).mpr
  exact ⟨0,by simp⟩

abbrev History (d : Input S) (ε : ℝ) (γ : ℝ → Input S) :=
  CanonicalEvolution (-4/c) u.H (Inside s u.t) d ε γ

variable {ε : ℝ} {γ : ℝ → Input S} {r t : ℝ}

theorem History.read (e : History u d ε γ) (ht : t ∈ Ioo (d.1-ε) (d.1+ε)) (x v : Point) :
    scaleAt x (shifted v (u.q (γ t))) = t :=
  (shifted_scaleAt ..).trans ((u.scale_read (e.admissible t ht) _).trans (e.scale t ht))

theorem History.separates (e : History u d ε γ)
    (hr : r ∈ Ioo (d.1-ε) (d.1+ε)) (ht : t ∈ Ioo (d.1-ε) (d.1+ε))
    {v w : Point} (h : shifted v (u.q (γ r)) = shifted w (u.q (γ t))) : r = t := by
  rw [← History.read u e hr 0 v,h,History.read u e ht]

theorem History.vacuum (e : History u d ε γ) (ht : t ∈ Ioo (d.1-ε) (d.1+ε)) :
    Vacuum c (u.z (γ t)) (u.W (γ t)) ↔ moment d = 0 := by
  rw [u.vacuum_iff (e.admissible t ht),e.conserved t ht]

theorem History.tangent (e : History u d ε γ) (ht : t ∈ Ioo (d.1-ε) (d.1+ε)) :
    IsCharacteristic u.reducedLiouville (γ t) (deriv γ t) ∧ (deriv γ t).1 = 1 := by
  rw [(e.ode t ht).deriv]
  exact ⟨u.characteristic (e.admissible t ht),rfl⟩

theorem Chart.evolve :
    ∃ (ε : ℝ) (_ : 0 < ε) (U : Set (Input S)) (_ : IsOpen U) (_ : (s,0,0) ∈ U)
      (Φ : Input S → ℝ → Input S) (L : ℝ≥0),
      (∀ d ∈ U, History u d ε (Φ d)) ∧
      (∀ τ ∈ Ioo (-ε) ε, LipschitzOnWith L (fun d => Φ d (d.1+τ)) U) ∧
      ContinuousOn (Function.uncurry Φ)
        {z : Input S × ℝ | z.1 ∈ U ∧ z.2 ∈ Ioo (z.1.1-ε) (z.1.1+ε)} :=
  exists_continuous_canonicalFlow (-4/c) u.smooth u.invariant u.near

#print axioms Chart.trace_metric
#print axioms Chart.scale_read
#print axioms Chart.characteristic
#print axioms History.read
#print axioms History.separates
#print axioms History.vacuum
#print axioms History.tangent
#print axioms Chart.evolve

end ADM.Quantum.LatticeChart

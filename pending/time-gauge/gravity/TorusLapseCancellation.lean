import TorusLapsePhysical
import LatticeGaugeCoercive
import LatticeShearPlanar

/-! # Eliminate undifferentiated shifts from the metric gauge pairing

Transport of a TT metric perturbation is orthogonal to the trace.
Pairing with the strain turns each convective derivative of ∂X into
the gradient of X·∂X minus a product of two first derivatives. -/
noncomputable section
namespace ADM.Quantum.TorusLapse
open TorusSpace Filter
open LocalHessian (sine cosine)
open LatticeTT (Lattice freqSq tensor removed radial)
open LatticeLift (div_add tensor_trace tensor_div)
open LatticeChart
open LatticeGauge (strain strain_entry)
open LatticeAtlas (Free)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 930000
open LatticeGauge (parts strain_eq complete square normSq positive compare)
open Finset
variable {h Z : Tensor R}

abbrev JX (X : Vec R) := jac chart X

def flatGauge (f : R) (X : Vec R) : Tensor R := f • (delta : Tensor R) + strain X

def perturbation (h Z : Tensor R) (f : R) (X : Vec R) : Tensor R :=
  f • Z + lie chart X h

def lowOrder (h Z : Tensor R) (f : R) (X : Vec R) : Tensor R :=
  f • Z + act (JX X) h + act h (transpose (JX X))

def quadratic (X : Vec R) : Tensor R :=
  act (JX X) (JX X) - chart.div X • JX X

theorem cut_jac (hh : Free h) (X : Vec R) : avg (pair h (JX X)) = 0 := by
  simp only [pair,JX,jac,map_sum,parts]
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  have he : ∑ i, chart.d i (h i j) = 0 := congrFun hh.div j
  rw [sum_neg_distrib,← map_sum,← sum_mul,he,zero_mul,map_zero,neg_zero]

theorem cut_strain (hh : Free h) (X : Vec R) : avg (pair h (strain X)) = 0 := by
  rw [strain_eq,pair_add,pair_transpose,sym_transpose hh.sym,map_add]
  change avg (pair h (JX X)) + avg (pair h (JX X)) = 0
  rw [cut_jac hh,add_zero]

theorem cut_flat (hh : Free h) (f : R) (X : Vec R) : avg (pair (flatGauge f X) h) = 0 := by
  rw [flatGauge,add_pair,scale_pair,hh.trace,mul_zero,zero_add,pair_comm,cut_strain hh]

theorem advect_jac (X : Vec R) :
    flow chart X (JX X) = JX (fun j => chart.dir X (X j)) - act (JX X) (JX X) := by
  funext i j
  change chart.dir X (chart.d i (X j)) =
    chart.d i (chart.dir X (X j)) - ∑ k, jac chart X i k * chart.d k (X j)
  rw [d_dir,add_sub_cancel_right]

theorem flow_trace_free (hh : Free h) (X : Vec R) : pair delta (flow chart X h) = 0 := by
  have d := hh.trace
  rw [pair_delta] at d
  rw [pair_delta]
  change ∑ i, chart.dir X (h i i) = 0
  rw [← dir_sum]
  change chart.dir X (diag h) = 0
  rw [d]
  simp [Electric.Chart.dir]

theorem transport_pair (hh : Free h) (X : Vec R) :
    avg (pair (JX X) (flow chart X h)) = avg (pair h (quadratic X)) := by
  have he : avg (densityRate chart X (pair (JX X) h)) = 0 :=
    each_density chart X integral _
  rw [densityRate,flow_pair,advect_jac,sub_pair,pair_comm _ h,map_add,map_add,map_sub,
    cut_jac hh] at he
  rw [quadratic,pair_sub,pair_mul,pair_comm h,pair_comm h,map_sub]
  linarith

theorem transport (hh : Free h) (f : R) (X : Vec R) :
    avg (pair (flatGauge f X) (flow chart X h)) = 2 * avg (pair h (quadratic X)) := by
  have hs : Sym (flow chart X h) := fun i j => congrArg _ (hh.sym i j)
  rw [flatGauge,add_pair,scale_pair,flow_trace_free hh,mul_zero,zero_add,
    strain_eq,pair_comm,pair_add,pair_transpose,sym_transpose hs]
  change avg (pair (flow chart X h) (JX X) + pair (flow chart X h) (JX X)) = _
  rw [pair_comm,map_add,transport_pair hh,two_mul]

theorem cancellation (hh : Free h) (Z : Tensor R) (f : R) (X : Vec R) :
    avg (pair (flatGauge f X) (perturbation h Z f X)) =
      avg (pair (flatGauge f X) (lowOrder h Z f X)) + 2 * avg (pair h (quadratic X)) := by
  have he : perturbation h Z f X = lowOrder h Z f X + flow chart X h := by
    rw [perturbation,lowOrder,lie_eq]
    unfold JX
    abel
  rw [he,pair_add,map_add,transport hh]

#print axioms cut_flat
#print axioms transport
#print axioms cancellation
end ADM.Quantum.TorusLapse

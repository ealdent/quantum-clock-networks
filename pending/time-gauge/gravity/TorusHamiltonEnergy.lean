import TorusHamiltonDeWitt

/-! # Separating the positive shear and rotation energies from the scale direction -/
noncomputable section
namespace ADM.Quantum.TorusModuli.Hamilton
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced
open EinsteinKinetic (MatJet)
open LatticeShear (generator)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000


open LatticeGauge (strain trace_strain normSq)
open EinsteinKinetic (T T_scale avg_T)

def curl (X : Vec R) := LatticeGauge.jac X - transpose (LatticeGauge.jac X)

theorem add_trace (A : Tensor R) (b : ℝ) :
    dewitt (A + b • delta) =
      dewitt A - T (4*b) * pair delta A - T (6*b^2) := by
  rw [dewitt,dewitt,T_scale]
  simp only [pair_add,add_pair,scale_pair,pair_mul,LatticeChart.delta_trace,
    pair_comm A delta]
  apply eval_ext
  intro x
  simp only [map_add,map_mul,map_sub,map_ofNat,map_pow,show ∀ t, eval x (T t) = t from fun _ => rfl]
  ring

theorem split {A : Tensor R} (ha : Transverse A) (X : Vec R) (a : ℝ) :
    avg (dewitt (A + (2*a:ℝ) • delta - strain X)) =
      avg (pair A A) + avg (pair (curl X) (curl X)) - 24*a^2 := by
  have hz : avg (pair delta (A - strain X)) = 0 := by
    have he : avg (chart.div X) = 0 := total_derivative integral X
    rw [pair_sub,ha.trace,trace_strain,two_mul,map_sub,map_zero,map_add,he]
    norm_num
  have ht (b : ℝ) : avg (T b) = b := by simpa [avg_one] using avg_T b 1
  rw [add_sub_right_comm,add_trace,map_sub,map_sub,tangential ha,avg_T,hz,ht]
  unfold curl
  ring

#print axioms add_trace
#print axioms split

end ADM.Quantum.TorusModuli.Hamilton

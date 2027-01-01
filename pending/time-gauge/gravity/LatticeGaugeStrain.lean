import LatticeChartRays

/-! # Flat shift energy and longitudinal cross term -/
noncomputable section
namespace ADM.Quantum.LatticeGauge
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced LatticeChart
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 800000


def strain (X : Vec R) := lie chart X delta
def jac (X : Vec R) : Tensor R := fun i j => chart.d i (X j)

theorem strain_entry (X : Vec R) (i j : I) :
    strain X i j = chart.d i (X j) + chart.d j (X i) := by
  have hd (k : I) : chart.d k ((delta : Tensor R) i j) = 0 := by
    unfold delta
    split <;> simp
  simp only [strain,lie,hd,mul_zero,zero_add,Finset.sum_add_distrib]
  simp [delta,ite_mul]

theorem strain_eq (X : Vec R) : strain X = jac X + transpose (jac X) := by
  funext i j
  exact strain_entry X i j

theorem trace_strain (X : Vec R) : pair delta (strain X) = 2 * chart.div X := by
  simp only [pair_delta,diag,strain_entry,Finset.sum_add_distrib,Electric.Chart.div,two_mul]

theorem parts (i : I) (a b : R) :
    avg (a * chart.d i b) = -avg (chart.d i a * b) := by
  have h := stokes i (a*b)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm b,map_add] at h
  exact eq_neg_of_add_eq_zero_left h

theorem cross (X : Vec R) :
    avg (pair (jac X) (transpose (jac X))) = avg ((chart.div X)^2) := by
  simp only [pair,transpose,jac,Electric.Chart.div,sq,Finset.sum_mul,Finset.mul_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [parts j,chart.commute j i,parts i]

theorem energy (X : Vec R) :
    avg (pair (strain X) (strain X)) =
    2 * avg (pair (jac X) (jac X)) + 2 * avg ((chart.div X)^2) := by
  have ht : transpose (transpose (jac X)) = jac X := rfl
  rw [strain_eq,pair_add,pair_comm,pair_add,pair_comm (jac X + _) (transpose _),
    pair_add,pair_transpose (transpose _) _,ht,pair_comm (transpose _) _,map_add,map_add,map_add,cross]
  ring

#print axioms strain_entry
#print axioms trace_strain
#print axioms energy

end ADM.Quantum.LatticeGauge

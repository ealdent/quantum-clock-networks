import SliceHorizonResponse

/-! # A single quadrature near one marked point attains a linear response -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal.Horizon
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
open HJ.Flow
open Tidal.Fock (Space ground embed ground_norm)
variable {c d t u z y ε e : ℝ}
def lamp := mask 0 3

def unitProbe (n : ℕ) : Setting := ⟨false,true,0,3,n,n⟩

theorem lamp_mean : 0 < avg lamp := by
  refine avg_pos_of_point _ (fun x => (mask_mem _ _ x).1) (liftCenter 0) ?_
  rw [lamp,mask_center]
  exact zero_lt_one

theorem lamp_cos {x : Point} (h : eval x lamp ≠ 0) :
    3/4 ≤ Real.cos (x 0) := by
  have hm : eval x (Patch.gauge (liftCenter 0)) < amount 3 :=
    lt_of_not_ge fun hn => h (mask_off 0 3 x hn)
  change (∑ j, (1-Real.cos (x j-liftCenter 0 j))) < amount 3 at hm
  have hl := (Finset.single_le_sum (f:=fun j => 1-Real.cos (x j-liftCenter 0 j))
    (fun j _ => sub_nonneg.mpr (Real.cos_le_one _)) (Finset.mem_univ 0)).trans_lt hm
  norm_num [amount,liftCenter] at hl
  linarith

theorem lamp_margin {x : Point} (h : eval x lamp ≠ 0) (ht : |t| ≤ 1/4) :
    1/2 ≤ Real.cos (t - x 0) := by
  have hv := cos_bound (t - x 0) (-(x 0))
  rw [sub_neg_eq_add,sub_add_cancel,Real.cos_neg] at hv
  linarith only [lamp_cos h,(abs_le.mp hv).1,ht]

theorem lamp_phase (z : ℝ) (x : Point) :
    eval x (C (flat z) (freq axial.val.1) axial.val.1 (offset true)) =
      Real.sin (z - x 0) := by
  have hp : LocalHessian.phase axial.val.1 x = x 0 := by
    simp [LocalHessian.phase,axial,basisVector]
  rw [C_eval,arg,hp,flat_eval,axial_freq,one_mul,offset,← sub_eq_add_neg,
    Real.cos_sub_pi_div_two]
#print axioms lamp_mean
#print axioms lamp_cos
#print axioms lamp_margin
#print axioms lamp_phase

end ADM.Slice.GraphFlux.ProperNormal.Horizon

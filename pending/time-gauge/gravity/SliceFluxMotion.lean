import SliceFluxSlip

/-! # The local scalar measured by a signed mode under an arbitrary motion -/
noncomputable section
namespace ADM.Slice.GraphFlux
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
variable {p q : Lattice} {T : R} {w r : ℝ}
open ProperNormal (adv)

theorem along_pair (T : R) (X : Vec R) (F : Data) (m : Label) (r : ℝ) :
    dot F (advectPair X (datum T m r)) =
      ((∑ i, (m.val.1 i:ℝ) • X i) - freq m.val.1 • adv X T) *
        dot F (datum T m (r-π/2)) := by
  rw [dot_sym]
  change left F (∑ i, X i • grad i (datum T m r)) = _
  rw [map_sum,sub_mul,Finset.sum_mul,adv,Finset.smul_sum,Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change dot (X i • grad i (datum T m r)) F = _
  rw [dot_scale,dot_sym _ F,axis_pair,mul_sub,mul_smul_comm,mul_smul_comm,
    smul_mul_assoc,smul_mul_assoc,mul_assoc]

theorem motion_pair (h : Spacelike T) (M : R) (X : Vec R) (F : Data) (m : Label) (r : ℝ) :
    avg (dot (tangentDensity T M F (drag X F)) (datum T m r)) =
      avg (slip T M X m.val.1 * dot F (datum T m (r-π/2))) := by
  unfold tangentDensity
  change avg (left (datum T m r) (_ + _)) = _
  rw [map_add,map_add]
  change avg (dot (drag X F) _) + avg (dot (curlOp _) _) = _
  rw [drag_dual,along_pair,temporal_pair h,← map_neg,← map_add]
  congr 1
  rw [slip,smul_add,sub_mul,sub_mul,add_mul,smul_mul_assoc (freq m.val.1) M]
  abel
#print axioms along_pair
#print axioms motion_pair

end ADM.Slice.GraphFlux

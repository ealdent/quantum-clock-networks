import SliceFluxAffine

/-! # Addition and subtraction of strong fields on the core -/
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
open Tidal.Fock (Core)

theorem action_add (h : Spacelike T) (F G : Data) (x : Core) :
    action T (F+G) x = action T F x + action T G x := by
  have hc (m : Label) : creator T (F+G) m.val = creator T F m.val + creator T G m.val := by
    simp only [creator_val,phasor_parts,map_add,mul_add,Complex.ofReal_add,add_mul]
    abel
  unfold action
  rw [← ((quantumSum h F x).summable.tsum_add (quantumSum h G x).summable)]
  apply tsum_congr
  intro m
  simp only [quantumTerm_eq,hc,map_add,add_smul]
  abel

theorem action_neg (T : R) (F : Data) (x : Core) :
    action T (-F) x = -action T F x := by
  have hc (m : Label) : creator T (-F) m.val = -creator T F m.val := by
    simp only [creator_val,phasor_parts,map_neg,mul_neg,Complex.ofReal_neg,neg_mul,neg_add]
  unfold action
  rw [← tsum_neg]
  apply tsum_congr
  intro m
  simp only [quantumTerm_eq,hc,map_neg,neg_smul,neg_add]

theorem action_sub (h : Spacelike T) (F G : Data) (x : Core) :
    action T (F-G) x = action T F x - action T G x := by
  rw [sub_eq_add_neg,action_add h,action_neg,sub_eq_add_neg]
#print axioms action_add
#print axioms action_neg
#print axioms action_sub

end ADM.Slice.GraphFlux

import SliceFluxOrderShift
import SliceFluxNormalBracket

/-! # Spatial composition and the induced inverse metric -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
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
def tangential (T W M N : R) : Vec R := fun i =>
  ∑ j, up T W i j * (N * chart.d j M - M * chart.d j N)

theorem v_bracket (h : Spacelike T) (W W' M N : R) :
    dv T W W' M N - dv T W W' N M + flowBracket (v T W M) (v T W N) =
      tangential T W M N := by
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,flowBracket,tangential,← spatial h W W' M N i,adv]
  abel

theorem flow_add_left (X Y Z : Vec R) :
    flowBracket (X+Y) Z = flowBracket X Z + flowBracket Y Z := by
  funext j
  simp only [flowBracket,Pi.add_apply,add_mul,mul_add,map_add,Finset.sum_add_distrib]
  abel

theorem flow_antisym (X Y : Vec R) : flowBracket X Y = -flowBracket Y X := by
  funext j
  simp only [flowBracket,Pi.neg_apply,neg_sub]

theorem flow_add_right (X Y Z : Vec R) :
    flowBracket X (Y+Z) = flowBracket X Y + flowBracket X Z := by
  rw [flow_antisym,flow_add_left,neg_add,← flow_antisym,← flow_antisym]

theorem v_sub (T W M N : R) : v T W (M-N) = v T W M - v T W N := by
  funext j
  rw [v,mul_sub,sub_mul]
  rfl
#print axioms v_bracket
#print axioms flow_add_left
#print axioms flow_antisym
#print axioms flow_add_right
#print axioms v_sub

end ADM.Slice.GraphFlux.ProperNormal

import SliceFluxShiftIdentify
import SliceFluxNormal

/-! # Three lapse pairs give the three columns of the inverse spatial metric -/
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
open Tidal.Fock (ground Core)

theorem marked_injective {M N W : R} {X Y : Vec R}
    (h : Spacelike T) (hw : ∀ x, 0 < eval x W)
    (he : ∀ F, changeReading T W M X F ground = changeReading T W N Y F ground) :
    M = N ∧ X = Y := by
  obtain ⟨hb,hv⟩ := motion_injective h he
  have he' : M = N := by
    apply eval_ext
    intro x
    have hr := congrArg (eval x) hb
    simp only [b,verticalFactor,map_mul] at hr
    exact mul_left_cancel₀ (mul_pos (hw x) (root_pos h x)).ne' hr
  subst N
  unfold velocity at hv
  refine ⟨rfl,?_⟩
  funext i
  apply eval_ext
  intro x
  have heq := congrArg (eval x) (congrFun hv i)
  simp only [Pi.add_apply,map_add] at heq
  exact add_left_cancel heq

theorem sn_sq (j : I) : cs j * cs j - sn j * -sn j = 1 := by
  apply eval_ext
  intro x
  rw [map_sub,map_mul,map_mul,map_neg,map_one]
  change Real.cos (x j) * Real.cos (x j) - Real.sin (x j) * -Real.sin (x j) = 1
  nlinarith [Real.sin_sq_add_cos_sq (x j)]

theorem recover_column (T W : R) (j : I) :
    tangential T W (sn j) (cs j) = fun i => up T W i j := by
  funext i
  unfold tangential
  rw [Finset.sum_eq_single j]
  · rw [d_sn,d_cs,if_pos rfl,if_pos rfl,sn_sq,mul_one]
  · intro k _ hn
    simp [d_sn,d_cs,hn]
  · simp
#print axioms marked_injective
#print axioms sn_sq
#print axioms recover_column

end ADM.Slice.GraphFlux.ProperNormal

import SliceFluxSeparatePhase
import LatticeTTSpan

/-! # Recover signed phase velocities from infinitesimal ground responses -/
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
open Tidal.Fock (ground)
open ProperNormal (adv)
variable {X Y : Vec R} {M N : R}

theorem slip_eq (h : Spacelike T)
    (he : ∀ F, motion T M X F ground = motion T N Y F ground)
    (hp : p ≠ 0) : slip T M X p = slip T N Y p := by
  let m : Label := ⟨(p,0),hp⟩
  apply sub_eq_zero.mp
  apply quadratures T m
  intro b F
  have ha := sample_pair h h (he F) (m,b)
  change avg (dot _ (datum T m (offset b))) = avg (dot _ (datum T m (offset b))) at ha
  rw [motion_pair h,motion_pair h] at ha
  rw [sub_mul,map_sub,sub_eq_zero]
  exact ha

theorem axis_ne (i : I) : basisVector i ≠ 0 := by
  intro he
  have hn := congrFun he i
  simp [basisVector] at hn

theorem slip_axis (T M : R) (X : Vec R) (i : I) :
    slip T M X (basisVector i) = X i - freq (basisVector i) • (M + adv X T) := by
  simp [slip,basisVector,ite_smul]

theorem slip_neg (T M : R) (X : Vec R) (p : Lattice) :
    slip T M X (-p) = -(∑ i, (p i:ℝ) • X i) - freq p • (M + adv X T) := by
  simp only [slip,Pi.neg_apply,Int.cast_neg,neg_smul,Finset.sum_neg_distrib,
    LatticeTT.frequency_neg]
#print axioms slip_eq
#print axioms axis_ne
#print axioms slip_axis
#print axioms slip_neg

end ADM.Slice.GraphFlux

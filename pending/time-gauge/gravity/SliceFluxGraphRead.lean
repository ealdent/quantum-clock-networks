import SliceFluxResonance
import TorusGravitonEdgeGlobal

/-! # Two fixed reference momenta separate all admissible time graphs -/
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
open Tidal.Fock (Space)
variable {U V : R} {x y : Space}

theorem no_shared_period {d : ℝ} (hd : Real.sin d = 0)
    (he : Real.sin (Real.sqrt 2 * d) = 0) : d = 0 := by
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hd
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp he
  rw [← hn,← mul_assoc] at hm
  have hr := mul_right_cancel₀ Real.pi_ne_zero hm
  have hs : (m : ℝ) ^ 2 = 2 * (n : ℝ) ^ 2 := by
    rw [hr,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hz : n = 0 := Osgood.Pair.Edge.sq_twice_sq (m:=m) (by exact_mod_cast hs)
  rw [← hn,hz,Int.cast_zero,zero_mul]

theorem graph_identified {k : Spacelike V} (h : Spacelike T) (g : Spacelike U)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (ha : Locked k x y T U axial) (hb : Locked k x y T U oblique) : T = U := by
  apply eval_ext
  intro z
  have hd := ha.resonance h g hx hy z
  have he := hb.resonance h g hx hy z
  rw [axial_freq,one_mul] at hd
  rw [oblique_freq] at he
  exact sub_eq_zero.mp (no_shared_period hd he)
#print axioms no_shared_period
#print axioms graph_identified

end ADM.Slice.GraphFlux

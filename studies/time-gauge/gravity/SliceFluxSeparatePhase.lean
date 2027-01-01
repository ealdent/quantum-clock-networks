import SliceFluxMotion

/-! # Two quadratures determine a smooth coefficient at every point -/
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
theorem dot_plane (T : R) (m : Label) (f : R) (r : ℝ) :
    dot (times (plane m.val.1 m.val.2) f) (datum T m (r-π/2)) =
      (4:ℝ) • (f * S T (freq m.val.1) m.val.1 r) := by
  have he := energy_plane m.property m.val.2 m.val.2
  rw [energy,if_pos rfl] at he
  simp only [datum,dot,times,pair_field,← add_smul,he,S_shift]

theorem scalar_separate {z : R} (h : ∀ f : R, avg (z * f) = 0) : z = 0 :=
  avg_square _ (h z)

theorem phase_separate {z : R} (T : R) (m : Label) (r : ℝ)
    (he : ∀ F, avg (z * dot F (datum T m (r-π/2))) = 0) :
    z * S T (freq m.val.1) m.val.1 r = 0 := by
  apply scalar_separate
  intro f
  have ha := he (times (plane m.val.1 m.val.2) f)
  rw [dot_plane,mul_smul_comm,map_smul,smul_eq_mul] at ha
  rw [mul_assoc,mul_comm (S _ _ _ _)]
  exact (mul_eq_zero.mp ha).resolve_left (by norm_num)

theorem quadratures {z : R} (T : R) (m : Label)
    (he : ∀ b F, avg (z * dot F (datum T m (offset b-π/2))) = 0) : z = 0 := by
  have hf := phase_separate T m (offset false) (he false)
  have hg := phase_separate T m (offset true) (he true)
  apply eval_ext
  intro x
  have ha := congrArg (eval x) hf
  have hb := congrArg (eval x) hg
  simp only [map_mul,map_zero,S_eval,offset,arg,add_zero,← sub_eq_add_neg,
    Real.sin_sub_pi_div_two] at ha hb
  rw [map_zero]
  by_contra hc
  have hi := (mul_eq_zero.mp ha).resolve_left hc
  have hj := neg_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left hc)
  have H := Real.sin_sq_add_cos_sq (freq m.val.1 * eval x T - LocalHessian.phase m.val.1 x)
  rw [hi,hj] at H
  norm_num at H
#print axioms dot_plane
#print axioms scalar_separate
#print axioms phase_separate
#print axioms quadratures

end ADM.Slice.GraphFlux

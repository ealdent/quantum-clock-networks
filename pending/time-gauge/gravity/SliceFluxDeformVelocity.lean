import SliceFluxDeformBase

/-! # First variation of every radiative amplitude at a moving graph -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set TorusSpace
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
open Quantum
open Quantum.LatticeTT (Lattice freq)
set_option synthInstance.maxSize 3600
set_option maxRecDepth 3900

variable {T : R}


theorem C_variation (T N : R) (w : ℝ) (p : Lattice) (r : ℝ) :
    Variation (fun s : ℝ => C (T+s • N) w p r) (-(w • (N * S T w p r))) := by
  apply variation_of_contDiffAt
  · intro x
    have he : (fun y : ℝ × Point => eval y.2 (C (T+y.1 • N) w p r)) =
        fun y => Real.cos (arg T w p r y.2 + w * (y.1 * eval y.2 N)) := by
      funext y
      rw [C_eval,arg,arg,map_add,map_smul,smul_eq_mul]
      congr 1
      ring
    rw [he]
    exact (((arg_smooth T w p r).comp contDiff_snd).add
      (contDiff_const.mul (contDiff_fst.mul ((smooth N).comp contDiff_snd)))).cos.contDiffAt
      |>.of_le (by simp)
  intro x
  have hv : HasDerivAt (fun s : ℝ => arg (T+s • N) w p r x) (w * eval x N) 0 := by
    simpa only [arg,map_add,map_smul,smul_eq_mul,one_mul] using
      (((((hasDerivAt_id' (0:ℝ)).mul_const (eval x N)).const_add (eval x T)).const_mul w).sub_const
        (LocalHessian.phase p x)).add_const r
  simp only [C_eval,map_neg,map_smul,smul_eq_mul,map_mul,S_eval]
  convert hv.cos using 1
  simp only [zero_smul,add_zero]
  ring

theorem datum_variation (T N : R) (m : Label) (r : ℝ) (F : Data) :
    Variation (fun s : ℝ => density (T+s • N) F (datum (T+s • N) m r))
      (-(freq m.val.1 • density T (N • F) (datum T m (r-π/2))) -
        dot (pencil (normal N) F) (datum T m r)) := by
  let G := times (plane m.val.1 m.val.2) 1
  have hv := (C_variation T N (freq m.val.1) m.val.1 r).mul
    (Variation.line (dot (gate T F) G) (-dot (pencil (normal N) F) G))
  simp only [density_gate,datum,dot_times _ _ (C _ _ _ _),dot_line,map_smul,dot_scale]
  convert hv using 1
  simp only [zero_smul,add_zero,G,S_shift,sub_eq_add_neg]
  apply eval_ext
  intro x
  simp only [map_add,map_neg,map_smul,map_mul,smul_eq_mul]
  ring

theorem flux_velocity (h : Spacelike T) (N : R) (m : Label) (r : ℝ) (F : Data) :
    HasDerivAt (fun s : ℝ => flux (T+s • N) F (datum (T+s • N) m r))
      (-flux T (N • evolve h F) (datum T m r)) 0 := by
  have hv := (datum_variation T N m r F).average
  rw [map_sub,map_neg,map_smul,smul_eq_mul] at hv
  change HasDerivAt (fun s : ℝ => flux (T+s • N) F (datum (T+s • N) m r))
    (-(freq m.val.1 * flux T (N • F) (datum T m (r-π/2))) -
      avg (dot (pencil (normal N) F) (datum T m r))) 0 at hv
  rw [← evolve_flux h,flux_product h,neg_sub,sub_right_comm,sub_self,zero_sub] at hv
  exact hv

theorem coefficient_velocity (h : Spacelike T) (N : R) (i : Index) (F : Data) :
    HasDerivAt (fun s : ℝ => coefficient (T+s • N) i F)
      (-coefficient T i (N • evolve h F)) 0 := by
  simp only [coefficient,LinearMap.smul_apply,test_apply,wave,smul_eq_mul]
  simpa only [mul_neg] using ((flux_velocity h N i.1 (offset i.2) F).const_mul ((2:ℝ)⁻¹))

#print axioms C_variation
#print axioms datum_variation
#print axioms flux_velocity
#print axioms coefficient_velocity
end ADM.Slice.GraphFlux

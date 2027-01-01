import SliceFluxDeformSpectrum
import SliceFluxDeformEntry

/-! # Every smooth radiative trace is a parallel section -/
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


variable {a : Index → ℝ}

private theorem osc_deriv (T N : R) (a : Index → ℝ) (i : Index) (x : Point) (s : ℝ) :
    HasDerivAt (fun r : ℝ => eval x (a i • osc (T+r • N) i))
      (eval x N * eval x (forward a (flipIndex i) • osc (T+s • N) (flipIndex i))) s := by
  have hv : HasDerivAt (fun r : ℝ => arg (T+r • N) (ν i) i.1.val.1 (offset i.2) x)
      (ν i * eval x N) s := by
    simpa only [arg,map_add,map_smul,smul_eq_mul,one_mul] using
      (((((hasDerivAt_id' s).mul_const (eval x N)).const_add (eval x T)).const_mul (ν i)).sub_const
        (LocalHessian.phase i.1.val.1 x)).add_const (offset i.2)
  have hs := hv.cos.const_mul (a i)
  simp only [map_smul,smul_eq_mul]
  simp_rw [osc,C_eval]
  convert hs using 1
  rw [← S_eval,S_flip,map_smul,smul_eq_mul,osc,C_eval]
  rcases i with ⟨m,b⟩
  cases b <;> simp [forward,flipIndex,ν] <;> ring

private theorem series_deriv (T N : R) (ha : Rapid a) (x : Point) :
    HasDerivAt (fun s : ℝ => eval x (series (T+s • N) ha))
      (eval x (N * series T ha.forward)) 0 := by
  have hb (i : Index) (s : ℝ) : ‖eval x N *
      eval x (forward a (flipIndex i) • osc (T+s • N) (flipIndex i))‖ ≤
      |eval x N| * |forward a (flipIndex i)| := by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (osc_bound _ _ _ _) (abs_nonneg _)
  have h := hasDerivAt_tsum
    ((ha.forward.absolute.comp_injective flipIndex.injective).mul_left (|eval x N|))
    (osc_deriv T N a · x) hb (series_at (T+(0:ℝ) • N) ha x).summable 0
  have hs := (flipIndex.hasSum_iff.mpr (series_at T ha.forward x)).mul_left (eval x N)
  rw [map_mul,← hs.tsum_eq]
  simpa only [_root_.zero_smul,add_zero,Function.comp_apply] using h

theorem series_variation (T N : R) (ha : Rapid a) :
    Variation (fun s : ℝ => series (T+s • N) ha) (N * series T ha.forward) := by
  apply variation_of_contDiffAt _ (series_deriv T N ha)
  intro x
  have hj : ContDiff ℝ ∞ (fun y : ℝ × Point => (eval y.2 (T+y.1 • N),y.2)) := by
    simp only [map_add,map_smul,smul_eq_mul]
    exact (((smooth T).comp contDiff_snd).add
      (contDiff_fst.mul ((smooth N).comp contDiff_snd))).prodMk contDiff_snd
  have he : (fun y : ℝ × Point => eval y.2 (series (T+y.1 • N) ha)) =
      (fun z : Joint => ∑' i, (trig a i ∘ ray i) z) ∘
        (fun y : ℝ × Point => (eval y.2 (T+y.1 • N),y.2)) := by
    funext y
    change (∑' i, eval y.2 (a i • osc (T+y.1 • N) i)) = _
    apply tsum_congr
    intro i
    rw [map_smul]; rfl
  rw [he]
  exact ((spacetime ha).comp hj).contDiffAt.of_le (by simp)

#print axioms series_variation
end ADM.Slice.GraphFlux

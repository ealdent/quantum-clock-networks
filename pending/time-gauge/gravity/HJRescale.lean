import HJPhase
import HJHessian
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # From infinitesimal dilation to finite changes of the spatial scale

The lapse and scalar are kept fixed. The parameter s is the logarithm
of the factor on q, twice the logarithm of the corresponding length.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

private theorem scale_positive (z : Q) (s : ℝ) :
    Admissible (Real.exp s • (g z).q) := by
  have ha : Admissible (g z).q := admissible z
  refine ⟨fun i j => by simp only [Pi.smul_apply, (g z).sq i j],
    fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [Pi.smul_apply, Pi.smul_apply, map_smul, smul_eq_mul]
    exact mul_pos (Real.exp_pos _) (ha.2.1 _)
  · have h := mul_pos (pow_pos (Real.exp_pos s) 2) (ha.2.2.1 x)
    simp only [minor₂, Pi.smul_apply, map_sub, map_mul, map_smul, smul_eq_mul] at h ⊢
    convert h using 1
    ring
  · have h := mul_pos (pow_pos (Real.exp_pos s) 3) (ha.2.2.2 x)
    simp only [det, Pi.smul_apply, map_add, map_sub, map_mul, map_smul, smul_eq_mul] at h ⊢
    convert h using 1
    ring

def rescale (s : ℝ) (z : Q) : Q :=
  config (Real.exp s • (g z).q) (phi z) (scale_positive z s)

def stretch (s : ℝ) : Module.End ℝ (Fields J) where
  toFun v j := match j with
    | none => v none
    | some i => Real.exp s • v (some i)
  map_add' v w := by funext j; cases j <;> simp [smul_add]
  map_smul' r v := by funext j; cases j <;> simp [smul_comm (Real.exp s) r]

theorem rescale_val (s : ℝ) (z : Q) : (rescale s z).val = stretch s z.val := by
  funext j
  cases j <;> rfl

theorem stretch_proj (s : ℝ) (v : Fields J) :
    stretch s (project region.flip v) = project region.flip (stretch s v) := by
  funext j
  rcases j with _ | ⟨i,k⟩
  · rfl
  · change Real.exp s • ((2:ℝ)⁻¹ • (v (some (i,k)) + v (some (k,i)))) =
      (2:ℝ)⁻¹ • (Real.exp s • v (some (i,k)) + Real.exp s • v (some (k,i)))
    rw [smul_comm, smul_add]

theorem stretch_neg (s : ℝ) (v : Fields J) : stretch s (stretch (-s) v) = v := by
  funext j
  cases j with
  | none => rfl
  | some i =>
    change Real.exp s • Real.exp (-s) • v (some i) = _
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

theorem rescale_zero (z : Q) : rescale 0 z = z := by
  apply Subtype.ext
  rw [rescale_val]
  funext j
  cases j with
  | none => rfl
  | some i =>
    change Real.exp 0 • z.val (some i) = _
    rw [Real.exp_zero, one_smul]

theorem stretch_move (s : ℝ) (z : Q) (v : Fields J) :
    (fun r => rescale s (region.calculus.vary z v r)) =ᶠ[𝓝 (0:ℝ)]
      (fun r => region.calculus.vary (rescale s z) (stretch s v) r) := by
  filter_upwards [region.near _ z.property v,
    region.near _ (rescale s z).property (stretch s v)] with r hv hs
  apply Subtype.ext
  change (rescale s (region.move z v r)).val = (region.move (rescale s z) (stretch s v) r).val
  rw [rescale_val, Region.move, Region.move, dif_pos hv, dif_pos hs]
  simp only [map_add, map_smul, stretch_proj, rescale_val]

theorem dilation_path (s : ℝ) (z : Q) :
    (fun r => rescale r z) =ᶠ[𝓝 s] (fun r =>
      region.calculus.vary (rescale s z) (metricDilation.X (rescale s z)) (Real.exp (r-s)-1)) := by
  have h : Tendsto (fun r => Real.exp (r-s)-1) (𝓝 s) (𝓝 0) := by
    simpa only [id_eq, sub_self, Real.exp_zero] using
      ((continuous_id.sub (continuous_const (y := s))).rexp.sub
      (continuous_const (y := (1:ℝ)))).tendsto s
  have m := move_line (rescale s z) ((g (rescale s z)).q,0) (g (rescale s z)).sq
  rw [dilation_X]
  filter_upwards [h.eventually m] with r hr
  apply Subtype.ext
  change (rescale r z).val = (region.move _ _ _).val
  rw [hr]
  funext j
  rcases j with _ | ⟨i,k⟩
  · exact (show phi z + (Real.exp (r-s)-1) • (0:R) = phi z by rw [smul_zero, add_zero]).symm
  · change Real.exp r • (g z).q i k = Real.exp s • (g z).q i k +
      (Real.exp (r-s)-1) • Real.exp s • (g z).q i k
    rw [smul_smul, ← add_smul, sub_mul, one_mul, ← Real.exp_add, sub_add_cancel,
      add_sub_cancel]

#print axioms stretch_neg
#print axioms stretch_move
#print axioms dilation_path
end ADM.Quantum.HJ

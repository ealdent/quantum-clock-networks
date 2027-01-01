import GowdyVolumeProductBase
import GowdyVolumeSubtractPhase

/-! # Reversible phase changes of Hilbert primitives -/

noncomputable section
namespace ADM.Gowdy.VolumeLocalClosed
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

open Weyl (phase phase_cont phase_add phase_zero)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {f h : ℝ → E} {b b' : ℝ → ℝ}

/-- A real phase contributes its logarithmic derivative inside the scalar action. -/
theorem HasLocal.phase_comp (hx : HasLocal f h)
    (hd : ∀ t, HasDerivAt b (b' t) t) (hc : Continuous b') :
    HasLocal (fun t => phase (b t) • f t)
      (fun t => phase (b t) • (h t + ((b' t:ℂ) * Complex.I) • f t)) := by
  have hb : Continuous b := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hy := hx.smul (a := fun t => phase (b t))
    (a' := fun t => phase (b t) * ((b' t:ℂ) * Complex.I))
    (fun t => VolumeSubtract.phase_deriv (hd t))
    ((phase_cont.comp hb).mul ((Complex.continuous_ofReal.comp hc).mul continuous_const))
  exact hy.congr EventuallyEq.rfl (Eventually.of_forall fun t => by
    dsimp only
    rw [smul_add, smul_smul])

theorem phase_comp_iff (hd : ∀ t, HasDerivAt b (b' t) t) (hc : Continuous b') :
    HasLocal (fun t => phase (b t) • f t)
      (fun t => phase (b t) • (h t + ((b' t:ℂ) * Complex.I) • f t)) ↔ HasLocal f h := by
  refine ⟨fun hy => ?_, fun hx => hx.phase_comp hd hc⟩
  have hz := hy.phase_comp (b := fun t => -b t) (b' := fun t => -b' t)
    (fun t => (hd t).neg) hc.neg
  refine hz.congr (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ?_)
  · dsimp only
    rw [smul_smul, ← phase_add, neg_add_cancel, phase_zero, one_smul]
  dsimp only
  rw [Complex.ofReal_neg, neg_mul, neg_smul,
    smul_comm ((b' t:ℂ) * Complex.I) (phase (b t)), ← smul_neg, ← smul_add,
    add_neg_cancel_right, smul_smul, ← phase_add, neg_add_cancel, phase_zero, one_smul]

theorem HasLocal.phase_mul (hx : HasLocal f h) (k : ℝ) :
    HasLocal (fun t => phase (k*t) • f t)
      (fun t => phase (k*t) • (h t + ((k:ℂ) * Complex.I) • f t)) :=
  hx.phase_comp (b := fun t => k*t) (b' := fun _ => k)
    (fun t => by simpa only [mul_one] using (hasDerivAt_id' t).const_mul k) continuous_const

theorem phase_mul_iff (k : ℝ) :
    HasLocal (fun t => phase (k*t) • f t)
      (fun t => phase (k*t) • (h t + ((k:ℂ) * Complex.I) • f t)) ↔ HasLocal f h :=
  phase_comp_iff (b := fun t => k*t) (b' := fun _ => k)
    (fun t => by simpa only [mul_one] using (hasDerivAt_id' t).const_mul k) continuous_const

#print axioms HasLocal.phase_comp
#print axioms phase_comp_iff
#print axioms HasLocal.phase_mul
#print axioms phase_mul_iff

end ADM.Gowdy.VolumeLocalClosed

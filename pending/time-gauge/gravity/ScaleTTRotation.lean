import ScaleTTCharge

/-! # Circular oscillator phases implement actual spatial pullbacks -/
noncomputable section
namespace ADM.Quantum.ScaleTT
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeChart Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 970000

variable {S T : Finset Site} {s c r : ℝ}

open LatticeCharge (rotate_sine rotate_cosine)

theorem angle (j : I) (t : ℝ) (i : ↥S) :
    LocalHessian.phase i.val.1.val (t • axis j) = (i.val.1.val j : ℝ) * t := by
  simpa [LocalHessian.phase] using LocalHessian.phase_axis i.val.1.val 0 j t

theorem sine (j : I) (t : ℝ) (x : Coord S) (i : ↥S) :
    orbit (t • axis j) x i 0 = Real.cos ((i.val.1.val j:ℝ)*t) * x i 0 -
      Real.sin ((i.val.1.val j:ℝ)*t) * x i 1 := by
  rw [orbit,rotate_sine,extend_at _ _ i.property,extend_at _ _ i.property,angle]

theorem cosine (j : I) (t : ℝ) (x : Coord S) (i : ↥S) :
    orbit (t • axis j) x i 1 = Real.sin ((i.val.1.val j:ℝ)*t) * x i 0 +
      Real.cos ((i.val.1.val j:ℝ)*t) * x i 1 := by
  rw [orbit,rotate_cosine,extend_at _ _ i.property,extend_at _ _ i.property,angle]

theorem Frame.decode_twist (b : Frame) (j : I) (t : ℝ) (z : Phase (Mode S)) :
    b.decode S (twist (phase (component j) t) z) = action (t • axis j) (b.decode S z) := by
  let a := phase (component (S := S) j) t
  change (z.1,b.q (fun i => a i * z.2 i),b.p (fun i => a i * z.2 i)) =
    (z.1,orbit (t • axis j) (b.q z.2),orbit (t • axis j) (b.p z.2))
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> funext i l <;> dsimp only
  all_goals
    rcases (show l = 0 ∨ l = 1 by omega) with rfl|rfl
    · rw [sine]
      simp [-Complex.ofReal_mul,-Complex.ofReal_neg,q,p,a,phase,component,Complex.mul_re,Complex.mul_im,
        Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,mul_comm t]
      ring
    rw [cosine]
  all_goals
    simp [-Complex.ofReal_mul,-Complex.ofReal_neg,q,p,a,phase,component,Complex.mul_re,Complex.mul_im,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,mul_comm t]
    ring

#print axioms Frame.decode_twist

end ADM.Quantum.ScaleTT

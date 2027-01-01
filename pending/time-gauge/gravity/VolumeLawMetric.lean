import VolumeLawIntegrate
import ADMVolume
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Pulling back full smooth ADM metric and scalar data
Only the first coordinate changes. All off-diagonal components and
arbitrary dependence on all three coordinates are retained.
-/
noncomputable section
namespace ADM.VolumeLaw
open TorusSpace Quantum
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 220000

variable {u : ℝ}

def factor (hu : |u| < 1) (a : ℝ) (i : I) : R := if i = 0 then jacField hu a else 1

theorem move_deriv (hu : |u| < 1) (a : ℝ) (x : Point) (i : I) :
    HasDerivAt (fun t : ℝ => move u a (x + t • axis i)) (eval x (factor hu a i) • axis i) 0 := by
  rw [hasDerivAt_pi]
  intro j
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j
      simp only [move_first,Pi.add_apply,Pi.smul_apply,axis,if_true,smul_eq_mul,mul_one,
        factor,jacField_eval]
      simpa only [Function.comp_def,add_zero,mul_one] using
        (angle_deriv hu a (x 0+0)).comp 0 ((hasDerivAt_id' (0:ℝ)).const_add (x 0))
    · simpa [axis,move,hj,Ne.symm hj] using hasDerivAt_const (0:ℝ) (x j)
  · by_cases hj : j = 0
    · subst j
      simpa [axis,move,hi] using hasDerivAt_const (0:ℝ) (angle u a (x 0))
    · by_cases he : i = j
      · subst j
        simpa [axis,move,factor,hi] using (hasDerivAt_id' (0:ℝ)).const_add (x i)
      · simpa [axis,move,hj,he] using hasDerivAt_const (0:ℝ) (x j)

theorem factor_inverse (hu : |u| < 1) (a : ℝ) (i : I) :
    pull hu a (factor (neg_valid hu) a i) * factor hu a i = 1 := by
  by_cases hi : i = 0
  · subst i
    exact jacField_inverse hu a
  · simp [factor,hi,pull_one]

def pullTensor (hu : |u| < 1) (a : ℝ) (q : Tensor R) : Tensor R :=
  fun i j => pull hu a (q i j) * factor hu a i * factor hu a j

theorem pullTensor_inverse (hu : |u| < 1) (a : ℝ) (q : Tensor R) :
    pullTensor hu a (pullTensor (neg_valid hu) a q) = q := by
  funext i j
  simp only [pullTensor,pull_mul,pull_inverse]
  calc
    _ = q i j * (pull hu a (factor (neg_valid hu) a i) * factor hu a i) *
        (pull hu a (factor (neg_valid hu) a j) * factor hu a j) := by ring
    _ = _ := by rw [factor_inverse,factor_inverse,mul_one,mul_one]

theorem pullTensor_det (hu : |u| < 1) (a : ℝ) (q : Tensor R) :
    det (pullTensor hu a q) = pull hu a (det q) * (jacField hu a)^2 := by
  simp [pullTensor,factor,det,pull_mul]
  ring

theorem pullTensor_minor (hu : |u| < 1) (a : ℝ) (q : Tensor R) :
    minor₂ (pullTensor hu a q) = pull hu a (minor₂ q) * (jacField hu a)^2 := by
  simp [pullTensor,factor,minor₂,pull_mul]
  ring

theorem pullTensor_admissible (hu : |u| < 1) (a : ℝ) {q : Tensor R} (h : Admissible q) :
    Admissible (pullTensor hu a q) := by
  obtain ⟨hs,h₁,h₂,h₃⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    rw [pullTensor,pullTensor,hs i j]
    ring
  · intro x
    simp only [pullTensor,factor,if_true,map_mul,pull_eval]
    exact mul_pos (mul_pos (h₁ _) (jacField_pos _ _ _)) (jacField_pos _ _ _)
  · intro x
    rw [pullTensor_minor,map_mul,pull_eval,map_pow]
    exact mul_pos (h₂ _) (pow_pos (jacField_pos _ _ _) _)
  · intro x
    rw [pullTensor_det,map_mul,pull_eval,map_pow]
    exact mul_pos (h₃ _) (pow_pos (jacField_pos _ _ _) _)

def pullConfig (hu : |u| < 1) (a : ℝ) (z : Q) : Q :=
  config (pullTensor hu a (g z).q) (pull hu a (phi z)) (pullTensor_admissible hu a (admissible z))

theorem pullConfig_q (hu : |u| < 1) (a : ℝ) (z : Q) :
    (g (pullConfig hu a z)).q = pullTensor hu a (g z).q := rfl

theorem pullConfig_phi (hu : |u| < 1) (a : ℝ) (z : Q) :
    phi (pullConfig hu a z) = pull hu a (phi z) := rfl

theorem pullConfig_inverse (hu : |u| < 1) (a : ℝ) (z : Q) :
    pullConfig hu a (pullConfig (neg_valid hu) a z) = z := by
  apply Subtype.ext
  rw [← data_eq (pullConfig _ _ _),pullConfig_q,pullConfig_q,pullTensor_inverse,
    pullConfig_phi,pullConfig_phi,pull_inverse,data_eq]

theorem pullConfig_volume (hu : |u| < 1) (a : ℝ) (z : Q) :
    (g (pullConfig hu a z)).v = pull hu a (g z).v * jacField hu a := by
  have he : (g (pullConfig hu a z)).v ^ 2 = (pull hu a (g z).v * jacField hu a)^2 := by
    rw [sq,g_square,pullConfig_q,pullTensor_det,← g_square,pull_mul,mul_pow,sq (pull hu a _)]
  apply eval_ext
  intro x
  apply (sq_eq_sq₀ (g_positive _ _).le (by
    rw [map_mul,pull_eval]
    exact (mul_pos (g_positive _ _) (jacField_pos _ _ _)).le)).mp
  rw [← map_pow,← map_pow,he]

theorem pullConfig_integral (hu : |u| < 1) (a : ℝ) (z : Q) :
    avg (g (pullConfig hu a z)).v = avg (g z).v := by
  rw [pullConfig_volume,avg_transform]

theorem pullConfig_smeared (hu : |u| < 1) (a : ℝ) (z : Q) (f : R) :
    avg (pull hu a f * (g (pullConfig hu a z)).v) = avg (f * (g z).v) := by
  rw [pullConfig_volume,← mul_assoc,← pull_mul,avg_transform]

#print axioms move_deriv
#print axioms pullTensor_admissible
#print axioms pullConfig_inverse
#print axioms pullConfig_volume
#print axioms pullConfig_smeared
end ADM.VolumeLaw

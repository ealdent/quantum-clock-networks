import TorusUniversalRadius

/-! # A centered fourth-degree test has no adverse contribution beyond the transition -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Universal
open TorusSpace Wheeler Filter Set
open AntiWick.Infinite (AllMode law)
open scoped InnerProductSpace
open LatticeCharge (Site)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

variable {σ : ℝ}

theorem outer_sq (ha : 0 < a) {v : ℝ} (hv : a^2/2 ≤ v^2) :
    single a v ^ 2 = a^2/4 := by
  have he : 1/2 ≤ v^2/a^2 := (le_div_iff₀ (pow_pos ha 2)).mpr (by linarith)
  have h : v^2 ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity : 0 < a^2/2) hv)
  rw [single,radial,mul_pow,factor_sq,outer he]
  have hv₀ : v ≠ 0 := by intro e; simp [e] at h
  field_simp

theorem plateau (ha : 0 < a) (hσ : 0 < σ) {y : ℝ}
    (hp : pivot a σ < 1/2) (hy : 1 < y^2) :
    radialSize a σ y = radialSize a σ (Real.sqrt (pivot a σ)) := by
  have he := pivot_eq hσ hp
  have hv : a^2/2 ≤ (σ*y)^2 := by
    rw [mul_pow]
    have hl := mul_lt_mul_of_pos_left hp (pow_pos hσ 2)
    have hr := mul_lt_mul_of_pos_left hy (pow_pos hσ 2)
    linarith
  apply (sq_eq_sq₀ (size_le ha σ _).1 (size_le ha σ _).1).mp
  rw [ref_sq a hσ ha,he,radialSize,sq_abs,outer_sq ha hv]

def diff (F : ℝ → ℝ) (a σ y : ℝ) :=
  weight (pivot a σ) y * (F (radialSize a σ y) - F (radialSize a σ (Real.sqrt (pivot a σ))))

theorem lower (ha : 0 < a) (hσ : 0 < σ) {F : ℝ → ℝ}
    (hf : StrictMonoOn F (Icc 0 a)) {y : ℝ} (hy : y^2 < pivot a σ) :
    0 < diff F a σ y := by
  rw [diff,factor_weight]
  have hc := pivot_le a σ
  have hp := second_pos (pivot_pos ha hσ) hc (y:=y) (Or.inr (by linarith))
  exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (sub_neg.mpr hy) hp)
    (sub_neg.mpr (hf (size_le ha σ _) (size_le ha σ _) (size_small ha hσ hy)))

theorem nonneg (ha : 0 < a) (hσ : 0 < σ) {F : ℝ → ℝ}
    (hf : StrictMonoOn F (Icc 0 a)) (y : ℝ) : 0 ≤ diff F a σ y := by
  rcases lt_or_ge (y^2) (pivot a σ) with hy|hy
  · exact (lower ha hσ hf hy).le
  by_cases h : pivot a σ = 1/2 ∨ y^2 ≤ 1
  · rw [diff,factor_weight]
    have hp := second_pos (pivot_pos ha hσ) (pivot_le _ _) h
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hy) hp.le)
      (sub_nonneg.mpr (hf.monotoneOn (size_le ha σ _) (size_le ha σ _) (size_large ha hσ hy)))
  push Not at h
  rw [diff,plateau ha hσ (lt_of_le_of_ne (pivot_le _ _) h.1) h.2,sub_self,mul_zero]

#print axioms plateau
#print axioms lower
#print axioms nonneg

end ADM.Quantum.TorusAtlas.Clip.Universal

import TorusUniversalScore

/-! # Comparing the recorded magnitude to a reference inside the unsaturated region -/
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

def radialSize (a σ y : ℝ) := |single a (σ*y)|

theorem size_le (ha : 0 < a) (σ y : ℝ) : radialSize a σ y ∈ Icc 0 a :=
  ⟨abs_nonneg _,single_le ha _⟩

theorem ref_sq (a : ℝ) (hσ : 0 < σ) (ha : 0 < a) :
    (radialSize a σ (Real.sqrt (pivot a σ)))^2 = σ^2 * pivot a σ := by
  have hp := Real.sq_sqrt (pivot_pos ha hσ).le
  have hs : (σ * Real.sqrt (pivot a σ))^2 ≤ a^2/4 := by
    rw [mul_pow,hp]; exact pivot_cap a hσ
  rw [radialSize,single,identity_on ha hs,sq_abs,mul_pow,hp]

theorem size_small (ha : 0 < a) (hσ : 0 < σ) {y : ℝ} (hy : y^2 < pivot a σ) :
    radialSize a σ y < radialSize a σ (Real.sqrt (pivot a σ)) := by
  have hm : (σ*y)^2 < σ^2 * pivot a σ := by
    rw [mul_pow]; exact mul_lt_mul_of_pos_left hy (pow_pos hσ 2)
  apply lt_of_pow_lt_pow_left₀ 2 (size_le ha σ _).1
  rw [ref_sq a hσ ha,radialSize,single,identity_on ha (hm.le.trans (pivot_cap _ hσ)),sq_abs]
  exact hm

theorem size_large (ha : 0 < a) (hσ : 0 < σ) {y : ℝ} (hy : pivot a σ ≤ y^2) :
    radialSize a σ (Real.sqrt (pivot a σ)) ≤ radialSize a σ y := by
  apply le_of_sq_le_sq _ (size_le ha σ _).1
  rw [ref_sq a hσ ha,radialSize,sq_abs,single]
  rcases le_total ((σ*y)^2) (a^2/4) with hv|hv
  · rw [identity_on ha hv,mul_pow]
    exact mul_le_mul_of_nonneg_left hy (sq_nonneg _)
  · rw [radial,mul_pow]
    exact (pivot_cap a hσ).trans (radial_ge ha hv)

#print axioms ref_sq
#print axioms size_small
#print axioms size_large

end ADM.Quantum.TorusAtlas.Clip.Universal

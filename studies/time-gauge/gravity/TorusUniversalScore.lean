import TorusQuadraticTestMoments
import TorusClipShape

/-! # A centered test of degree four adapts to any ratio of clip radius to Gaussian width -/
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

open AntiWick.Infinite.Quadrature (scaleTest)

def pivot (a σ : ℝ) := min (1/2) (a^2/4/σ^2)
def first (r : ℝ) := 3/4-r^2
def last (r : ℝ) := r-1/2
def weight (r y : ℝ) := scaleTest (first r) (last r) y

theorem pivot_pos {σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) : 0 < pivot a σ := by
  unfold pivot; positivity

theorem pivot_le (a σ : ℝ) : pivot a σ ≤ 1/2 := min_le_left _ _

theorem pivot_cap (a : ℝ) {σ : ℝ} (hσ : 0 < σ) : σ^2 * pivot a σ ≤ a^2/4 :=
  (le_div_iff₀' (pow_pos hσ 2)).mp (min_le_right _ _)

theorem pivot_eq {σ : ℝ} (hσ : 0 < σ) (hp : pivot a σ < 1/2) :
    σ^2 * pivot a σ = a^2/4 := by
  unfold pivot at *
  rw [min_eq_right (le_of_not_ge (by intro h; rw [min_eq_left h] at hp; exact hp.false))]
  field_simp

theorem factor_weight (r y : ℝ) :
    weight r y = (y^2-r) * (3/4-r/2-(1/2-r)*y^2) := by
  unfold weight scaleTest first last
  ring

theorem second_pos {r y : ℝ} (hr : 0 < r) (hc : r ≤ 1/2)
    (h : r = 1/2 ∨ y^2 ≤ 1) :
    0 < 3/4-r/2-(1/2-r)*y^2 := by
  rcases h with h|h
  · rw [h]; norm_num
  · nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr h)]

#print axioms pivot_cap
#print axioms factor_weight
#print axioms second_pos

end ADM.Quantum.TorusAtlas.Clip.Universal

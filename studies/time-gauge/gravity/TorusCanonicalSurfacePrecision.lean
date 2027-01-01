import TorusCanonicalSurfacePerturb

/-! # Rational TT tables with a specified scale of rounding error -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice (kick kick_unitary kick_norm)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index creator creator_sum creator_zero pulse
  pulse_norm inverseAt wave flipIndex probeFactor arm chance)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1500000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C : ℝ}

open scoped Classical
variable (P : Apparatus ρ w D) (h : ℝ) (n : ℕ)

/-- One error allowance per complex amplitude. The oscillator count and number
of signed TT modes can grow arbitrarily rapidly along the schedule. -/
def precision : ℝ := |h| / (1 + sensitivity P h n)

theorem precision_pos (hh : 0 < h) : 0 < precision P h n :=
  div_pos (abs_pos.mpr hh.ne') (add_pos_of_pos_of_nonneg one_pos (sensitivity_nonneg P h n))

theorem precision_cost : sensitivity P h n * precision P h n ≤ |h| := by
  have hs := sensitivity_nonneg P h n
  rw [precision,← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith [abs_nonneg h]

/-- A finite pair of rationals for each signed mode, with no continuity
requirement on the programmer. -/
abbrev Rationals := ↥(modes P h) → ℚ × ℚ

def values (R : Rationals P h) : Table P h :=
  fun k => Complex.mk ((R k).1:ℝ) ((R k).2:ℝ)

private theorem rational (z : ℂ) {δ : ℝ} (hd : 0 < δ) :
    ∃ p : ℚ × ℚ, ‖Complex.mk (p.1:ℝ) (p.2:ℝ) - z‖ ≤ δ := by
  obtain ⟨x,hx,hx'⟩ := exists_rat_btwn (by linarith : z.re - δ/2 < z.re + δ/2)
  obtain ⟨y,hy,hy'⟩ := exists_rat_btwn (by linarith : z.im - δ/2 < z.im + δ/2)
  refine ⟨(x,y),(Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  change |(x:ℝ) - z.re| + |(y:ℝ) - z.im| ≤ δ
  exact (add_le_add (abs_le.mpr (by constructor <;> linarith : -(δ/2) ≤ (x:ℝ) - z.re ∧
    (x:ℝ)-z.re ≤ δ/2)) (abs_le.mpr (by constructor <;> linarith :
      -(δ/2) ≤ (y:ℝ)-z.im ∧ (y:ℝ)-z.im ≤ δ/2))).trans_eq (add_halves _)

theorem approximate (hh : 0 < h) (q : Source) :
    ∃ R : Rationals P h, ∀ k, ‖values P h R k - load P h q k‖ ≤ precision P h n := by
  choose R hR using fun k => rational (load P h q k) (precision_pos P h n hh)
  exact ⟨R,hR⟩

theorem precise_kick (hh : 0 < h) {q : Source} {A : Table P h}
    (ha : ∀ k, ‖A k - load P h q k‖ ≤ precision P h n)
    (l : ℝ) (z : ↥neutral) :
    ‖tableKick P h n A l z - (fire P q n h l).val z‖ ≤ h * |l| * ‖z‖ := by
  rw [← tableKick_eq]
  have he := precision_cost P h n
  rw [abs_of_pos hh] at he
  refine (kick_diff (precision_pos P h n hh).le ha n l z).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (abs_nonneg l)) (norm_nonneg _)

#print axioms precision_cost
#print axioms approximate
#print axioms precise_kick
end ADM.Quantum.Osgood.Quadratic.Canonical.Surface

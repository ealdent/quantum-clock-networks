import TorusCanonicalPure

/-! # A rank-one comparison for the entire operator ball -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode)
open ADM.Slice.Tidal.Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c} {K : Set Fock.Space} {ε C : ℝ}
variable (ρ : TorusQuantum.Width) (w : Window u a)
variable (J : Reserve E)

namespace Apparatus
open Pair.Sample (ev IsPOVM)
variable {ρ w J} {D : Layout J} (P : Apparatus ρ w D)
variable {x y : Fock.Space} {B : Device}

theorem mean_diff (hb : ‖B‖ ≤ 1) (x z : Fock.Space) :
    |mean x B - mean z B| ≤ ‖x-z‖ * (‖x‖ + ‖z‖) := by
  have hn (v : Fock.Space) : ‖B v‖ ≤ ‖v‖ := (B.le_of_opNorm_le hb v).trans_eq (one_mul _)
  have hid : ⟪x,B x⟫_ℂ - ⟪z,B z⟫_ℂ = ⟪x-z,B x⟫_ℂ + ⟪z,B (x-z)⟫_ℂ := by
    rw [inner_sub_left,map_sub,inner_sub_right]
    abel
  rw [mean_eq,mean_eq,← Complex.sub_re,hid,mul_add,mul_comm ‖x-z‖ ‖z‖]
  exact (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans
    (add_le_add ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hn x) (norm_nonneg _)))
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hn _) (norm_nonneg _)))))

theorem sandwich (he : 0 < ε) (hy : ‖y‖ = 1) (hb : ‖B‖ ≤ 1) (x : Fock.Space) :
    ε * |mean x (B - mean y B • rayOp y)| ≤
      mean x (ε^2 • (1:Device) + (1 - rayOp y)) := by
  have hn : ‖rayOp y x‖ ≤ ‖x‖ := by
    simpa [hy] using (rayOp y).le_of_opNorm_le (ray_norm y) x
  rw [map_sub,map_smul,smul_eq_mul,mul_comm (mean y B),← trimmed_mean,
    map_add,map_smul,smul_eq_mul,mean_one,ray_residual hy]
  calc
    _ ≤ ε * (‖x-rayOp y x‖ * (‖x‖ + ‖x‖)) := by
      exact mul_le_mul_of_nonneg_left ((mean_diff hb _ _).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hn) (norm_nonneg _))) he.le
    _ ≤ _ := by nlinarith [sq_nonneg (ε*‖x‖ - ‖x-rayOp y x‖)]

theorem positive_sandwich (φ : Device →ₗ[ℝ] ℝ)
    (pos : ∀ B, (∀ x, 0 ≤ mean x B) → 0 ≤ φ B)
    {A D : Device} (h : ∀ x, ε * |mean x A| ≤ mean x D) (he : 0 < ε) :
    ε * |φ A| ≤ φ D := by
  have up := pos (D - ε • A) (fun x => by
    rw [map_sub,map_smul,smul_eq_mul]
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (le_abs_self _) he.le).trans (h x)))
  have lo := pos (D + ε • A) (fun x => by
    rw [map_add,map_smul,smul_eq_mul]
    have hh := (mul_le_mul_of_nonneg_left (neg_le_abs (mean x A)) he.le).trans (h x)
    linarith only [hh])
  simp only [map_sub,map_add,map_smul,smul_eq_mul] at up lo
  rw [← abs_of_pos he,← abs_mul,abs_le]
  constructor <;> linarith only [up,lo]

theorem pure_bound (φ : Device →ₗ[ℝ] ℝ)
    (pos : ∀ B, (∀ x, 0 ≤ mean x B) → 0 ≤ φ B) (h1 : φ 1 ≤ 1)
    (he : 0 < ε) (hy : ‖y‖ = 1) (h : |φ (rayOp y)-1| < ε^2) (hb : ‖B‖ ≤ 1) :
    |φ B - mean y B| < 2*ε+ε^2 := by
  have hu := positive_sandwich φ pos (sandwich he hy hb) he
  simp only [map_add,map_sub,map_smul,smul_eq_mul] at hu
  have ha : |φ B - mean y B * φ (rayOp y)| < 2*ε := by
    apply lt_of_mul_lt_mul_left _ he.le
    nlinarith only [hu,h1,(abs_lt.mp h).1,mul_le_mul_of_nonneg_left h1 (sq_nonneg ε)]
  have hn : |mean y B| ≤ 1 := by simpa [hy] using mean_le hb y
  apply (abs_sub_le _ (mean y B * φ (rayOp y)) _).trans_lt
  apply add_lt_add ha
  rw [← mul_sub_one,abs_mul]
  exact ((mul_le_mul_of_nonneg_right hn (abs_nonneg _)).trans_eq (one_mul _)).trans_lt h

#print axioms mean_diff
#print axioms sandwich
#print axioms positive_sandwich
#print axioms pure_bound

end Apparatus

end ADM.Quantum.Osgood.Quadratic.Canonical

import SliceHorizonLower

/-! # A binary change of law at one node of an adaptive experiment -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal.Horizon
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
open HJ.Flow
open Tidal.Fock (Space ground embed ground_norm)
variable {c d t u z y ε e : ℝ}
def mix (a x y : ℝ) := a*x + (1-a)*y

theorem mix_nonneg {a x y : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ mix a x y :=
  add_nonneg (mul_nonneg ha.1 hx) (mul_nonneg (sub_nonneg.mpr ha.2) hy)

theorem mix_step {a b x y u v B : ℝ} (hb : b ∈ Icc (0:ℝ) 1)
    (hx : x ^ 2 ≤ B*u) (hy : y ^ 2 ≤ B*v)
    (hk : (mix a x y)^2 ≤ e * mix b (x^2) (y^2)) (he : 0 ≤ e) :
    (mix a x y)^2 ≤ e * B * mix b u v := by
  rw [mul_assoc e]
  refine hk.trans (mul_le_mul_of_nonneg_left ?_ he)
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left hx hb.1,
    mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hb.2)]

theorem mix_convex {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (x y : ℝ) :
    (mix a x y)^2 ≤ 1 * mix a (x^2) (y^2) := by
  unfold mix
  linarith only [mul_nonneg (mul_nonneg ha.1 (sub_nonneg.mpr ha.2)) (sq_nonneg (x-y))]

theorem mix_chi {a b : ℝ} (hb : b ∈ Icc (1/16:ℝ) (15/16))
    (hab : |a-b| ≤ ε) (x y : ℝ) :
    (mix a x y)^2 ≤ (1 + 32*ε^2) * mix b (x^2) (y^2) := by
  have h₀ : b ∈ Icc (0:ℝ) 1 := ⟨by linarith [hb.1],by linarith [hb.2]⟩
  have h₁ : 1/32 ≤ b*(1-b) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hb.1) (sub_nonneg.mpr hb.2)]
  have h₂ : (a-b)^2 ≤ ε^2 := sq_le_sq.mpr (hab.trans (le_abs_self _))
  have h₃ : b*(1-b) + (a-b)^2 ≤ b*(1-b) * (1+32*ε^2) := by
    linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg ε),h₂]
  apply le_of_mul_le_mul_left _ (by linarith only [h₁] : 0 < b*(1-b))
  rw [← mul_assoc (b * (1 - b)) (1+32*ε^2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₃ (mix_nonneg h₀ (sq_nonneg x) (sq_nonneg y)))
  unfold mix
  linarith only [sq_nonneg (b*(1-a)*x - a*(1-b)*y)]
#print axioms mix_nonneg
#print axioms mix_step
#print axioms mix_convex
#print axioms mix_chi

end ADM.Slice.GraphFlux.ProperNormal.Horizon

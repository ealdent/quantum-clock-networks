import GowdyGeometryFields
import Mathlib.Data.Real.Sqrt

/-!
# The polarized four-metric, inverse and normalized orbit area

Torre (2.1) fixes the ansatz and coordinates, with constant l set to one.
The Levi-Civita and Ricci definitions below are the coordinate formulas for
a four-metric independent of y,z. All sixteen Ricci components are retained.
-/

noncomputable section
namespace ADM.Gowdy
open Finset
set_option maxHeartbeats 700000

abbrev Four := Fin 4
abbrev Tensor4 := Four → Four → Field
abbrev Connection4 := Four → Four → Four → Field

/-- The first coordinate is t, the second x. The Killing derivatives vanish. -/
def partialD : Four → Field → Field := ![dt, dx, fun _ => 0, fun _ => 0]

def diagonal (d : Four → Field) : Tensor4 := fun i j => if i = j then d i else 0

def base (φ γ : Field) (p : ℝ × ℝ) : ℝ := Real.exp (γ p - φ p)
def fiberY (φ : Field) (p : ℝ × ℝ) : ℝ := p.1^2 * Real.exp (-φ p)
def fiberZ (φ : Field) (p : ℝ × ℝ) : ℝ := Real.exp (φ p)

def diagonalData (φ γ : Field) : Four → Field :=
  ![-base φ γ, base φ γ, fiberY φ, fiberZ φ]

def metric (φ γ : Field) : Tensor4 := diagonal (diagonalData φ γ)
def inverse (φ γ : Field) : Tensor4 := diagonal (fun i p => (diagonalData φ γ i p)⁻¹)

/-- First index upper, last two indices lower. -/
def levi (g b : Tensor4) : Connection4 := fun i j k p =>
  ∑ l, b i l p / 2 * (partialD j (g l k) p + partialD k (g j l) p - partialD l (g j k) p)

/-- R_ij = ∂_k Γ^k_ij − ∂_j Γ^k_ik + Γ^k_ij Γ^l_kl − Γ^l_ik Γ^k_jl. -/
def ricci (G : Connection4) : Tensor4 := fun i j p =>
  ∑ k, (partialD k (G k i j) p - partialD j (G k i k) p +
    ∑ l, (G k i j p * G l k l p - G l i k p * G k j l p))

def connection (φ γ : Field) := levi (metric φ γ) (inverse φ γ)
def Ric (φ γ : Field) := ricci (connection φ γ)
def Vacuum (φ γ : Field) : Prop :=
  ∀ p : ℝ × ℝ, 0 < p.1 → ∀ i j, Ric φ γ i j p = 0

variable (φ γ : Field) (p : ℝ × ℝ) (hp : 0 < p.1)

theorem base_pos : 0 < base φ γ p := Real.exp_pos _
theorem fiberZ_pos : 0 < fiberZ φ p := Real.exp_pos _

theorem connection_diag (i j k : Four) :
    connection φ γ i j k p = (diagonalData φ γ i p)⁻¹ / 2 *
      (partialD j (metric φ γ i k) p + partialD k (metric φ γ j i) p -
        partialD i (metric φ γ j k) p) := by
  unfold connection levi
  rw [sum_eq_single i]
  · simp only [inverse, diagonal, if_true]
  · intro l _ hl
    simp [inverse, diagonal, Ne.symm hl]
  · simp

include hp

theorem fiberY_pos : 0 < fiberY φ p := mul_pos (sq_pos_of_pos hp) (Real.exp_pos _)

theorem signature :
    metric φ γ 0 0 p < 0 ∧ 0 < metric φ γ 1 1 p ∧
      0 < metric φ γ 2 2 p ∧ 0 < metric φ γ 3 3 p :=
  ⟨neg_neg_of_pos (base_pos φ γ p), base_pos φ γ p, fiberY_pos φ p hp, fiberZ_pos φ p⟩

theorem inverse_identity (i j : Four) :
    (∑ l, inverse φ γ i l p * metric φ γ l j p) = if i = j then (1:ℝ) else 0 := by
  have hi : diagonalData φ γ i p ≠ 0 := by
    fin_cases i
    · exact neg_ne_zero.mpr (base_pos φ γ p).ne'
    · exact (base_pos φ γ p).ne'
    · exact (fiberY_pos φ p hp).ne'
    · exact (fiberZ_pos φ p).ne'
  rw [sum_eq_single i]
  · by_cases he : i = j
    · subst j
      simp [inverse, metric, diagonal, hi]
    · simp [inverse, metric, diagonal, he]
  · intro l _ hl
    simp [inverse, diagonal, Ne.symm hl]
  · simp

/-- Area density of a Killing orbit. Its total area for period 2π in
both y and z is this density times the coordinate area (2π)². -/
def area (φ γ : Field) : Field := fun p =>
  Real.sqrt (metric φ γ 2 2 p * metric φ γ 3 3 p - metric φ γ 2 3 p * metric φ γ 3 2 p)

theorem area_eq : area φ γ p = p.1 := by
  change Real.sqrt (p.1^2 * Real.exp (-φ p) * Real.exp (φ p) - 0 * 0) = _
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, zero_mul,
    sub_zero, Real.sqrt_sq hp.le]

def gradientNorm (b : Tensor4) (f : Field) (p : ℝ × ℝ) : ℝ :=
  ∑ i, ∑ j, b i j p * partialD i f p * partialD j f p

theorem area_gradient :
    gradientNorm (inverse φ γ) (area φ γ) p = -(base φ γ p)⁻¹ := by
  have ht : dt (area φ γ) p = 1 := (dt_congr (g := Prod.fst) (area_eq φ γ) p hp).trans
    (hasDerivAt_id' p.1).deriv
  have hx : dx (area φ γ) p = 0 := (dx_congr (g := Prod.fst) (area_eq φ γ) p hp).trans
    (hasDerivAt_const p.2 p.1).deriv
  simp [gradientNorm, Fin.sum_univ_four, partialD, ht, hx, inverse, diagonal, diagonalData]

theorem area_timelike : gradientNorm (inverse φ γ) (area φ γ) p < 0 := by
  rw [area_gradient φ γ p hp]
  exact neg_neg_of_pos (inv_pos.mpr (base_pos φ γ p))

#print axioms signature
#print axioms inverse_identity
#print axioms connection_diag
#print axioms area_eq
#print axioms area_gradient
#print axioms area_timelike

end ADM.Gowdy

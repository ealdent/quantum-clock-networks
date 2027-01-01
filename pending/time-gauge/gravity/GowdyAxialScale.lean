import GowdyAxialScaleBase

/-! # The scaled metric and its physical orbit area on the positive half-plane -/
noncomputable section
namespace ADM.Gowdy.AxialScale
open Finset
open scoped ContDiff ENat
set_option maxHeartbeats 750000

variable {L : ℝ} {φ γ : Field}
open Filter Set
open scoped Topology

/-- Area per unit coordinate area of the Killing orbit, computed from the scaled tensor. -/
def area (L : ℝ) (φ γ : Field) : Field := fun p =>
  Real.sqrt (metric L φ γ 2 2 p * metric L φ γ 3 3 p -
    metric L φ γ 2 3 p * metric L φ γ 3 2 p)

theorem area_smul (hL : 0 < L) (φ γ : Field) : area L φ γ = L • Gowdy.area φ γ := by
  funext p
  simp only [area, Gowdy.area, metric_apply, Pi.smul_apply, smul_eq_mul]
  calc
    _ = Real.sqrt (L^2 * (Gowdy.metric φ γ 2 2 p * Gowdy.metric φ γ 3 3 p -
        Gowdy.metric φ γ 2 3 p * Gowdy.metric φ γ 3 2 p)) := by congr 1; ring
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL.le]

theorem area_eq (hL : 0 < L) (φ γ : Field) (p : ℝ × ℝ) (hp : 0 < p.1) :
    area L φ γ p = L * p.1 := by
  rw [area_smul hL, Pi.smul_apply, smul_eq_mul, Gowdy.area_eq φ γ p hp]

theorem area_t (hL : 0 < L) (φ γ : Field) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun u => area L φ γ (u,x)) L t := by
  apply HasDerivAt.congr_of_eventuallyEq (f := fun u => L * u)
  · simpa only [mul_one] using (hasDerivAt_id' t).const_mul L
  filter_upwards [lt_mem_nhds ht] with u hu
  exact area_eq hL φ γ (u,x) hu

theorem area_strictMono (hL : 0 < L) (φ γ : Field) (x : ℝ) :
    StrictMonoOn (fun t => area L φ γ (t,x)) (Ioi 0) := by
  intro s hs t ht hst
  change area L φ γ (s,x) < area L φ γ (t,x)
  rw [area_eq hL φ γ (s,x) hs, area_eq hL φ γ (t,x) ht]
  exact mul_lt_mul_of_pos_left hst hL

theorem area_gradient (hL : 0 < L) (φ γ : Field) (p : ℝ × ℝ) (hp : 0 < p.1) :
    gradientNorm (inverse L φ γ) (area L φ γ) p = -L / Real.exp (γ p - φ p) := by
  rw [area_smul hL, inverse, gradient_smul hL.ne', Gowdy.area_gradient φ γ p hp,
    base, div_eq_mul_inv, neg_mul, mul_neg]

theorem area_timelike (hL : 0 < L) (φ γ : Field) (p : ℝ × ℝ) (hp : 0 < p.1) :
    gradientNorm (inverse L φ γ) (area L φ γ) p < 0 := by
  rw [area_gradient hL φ γ p hp]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hL) (Real.exp_pos _)

variable {r : WithTop ℕ∞} {p : ℝ × ℝ}

private theorem diagonal_smooth (hφ : ContDiffAt ℝ r φ p) (hγ : ContDiffAt ℝ r γ p) (i : Four) :
    ContDiffAt ℝ r (diagonalData φ γ i) p := by
  fin_cases i
  · exact (hγ.sub hφ).exp.neg
  · exact (hγ.sub hφ).exp
  · exact (contDiffAt_fst.pow 2).mul hφ.neg.exp
  · exact hφ.exp

theorem metric_smooth (L : ℝ) (hφ : ContDiffAt ℝ r φ p) (hγ : ContDiffAt ℝ r γ p) (i j : Four) :
    ContDiffAt ℝ r (metric L φ γ i j) p := by
  by_cases h : i = j
  · subst j
    change ContDiffAt ℝ r (L • diagonal (diagonalData φ γ) i i) p
    rw [diagonal, if_pos rfl]
    exact contDiffAt_const.smul (diagonal_smooth hφ hγ i)
  rw [diagonal_metric L φ γ i j h]
  exact contDiffAt_const

theorem inverse_smooth (L : ℝ) (hφ : ContDiffAt ℝ r φ p) (hγ : ContDiffAt ℝ r γ p)
    (hp : 0 < p.1) (i j : Four) : ContDiffAt ℝ r (inverse L φ γ i j) p := by
  change ContDiffAt ℝ r (L⁻¹ • diagonal (fun k q => (diagonalData φ γ k q)⁻¹) i j) p
  unfold diagonal
  split
  · have hn : diagonalData φ γ i p ≠ 0 := by
      fin_cases i
      · exact neg_ne_zero.mpr (base_pos φ γ p).ne'
      · exact (base_pos φ γ p).ne'
      · exact (fiberY_pos φ p hp).ne'
      · exact (fiberZ_pos φ p).ne'
    exact contDiffAt_const.smul ((diagonal_smooth hφ hγ i).inv hn)
  rw [smul_zero]
  exact contDiffAt_const

#print axioms area
#print axioms area_smul
#print axioms area_eq
#print axioms area_t
#print axioms area_strictMono
#print axioms area_gradient
#print axioms area_timelike
#print axioms metric_smooth
#print axioms inverse_smooth

end ADM.Gowdy.AxialScale

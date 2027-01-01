import LapsePairRise

/-! # The exact volume support detected by a varying lapse ratio -/
noncomputable section
namespace ADM.LapseShell.Dual
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open Torus TorusSpace Phase Quantum MeasureTheory Finset
open scoped Real
set_option maxRecDepth 3500
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {A : Ω → R →ₗ[ℝ] ℝ}
  {l m : R} (P : Patch l m)
variable {d : Cap.Density Ω} {κ : ℝ}
/-- If any state weight sees positive volume in the chosen support,
the total contact is nonzero even when the lapse changes sign. -/
def Blank (d : Cap.Density Ω) (x : Torus.State μ F) :=
  ∀ᵐ z ∂μ, x z ≠ 0 → ∀ᵐ y ∂Cap.ν, Cap.sample P.w y ≠ 0 → d.v z y = 0

theorem sign_at (x : Point) : 0 ≤ P.c * eval x (l*P.w*P.w) := by
  simp only [map_mul]
  by_cases hx : eval x P.w = 0
  · simp [hx]
  rw [mul_assoc (eval x l),← mul_assoc]
  exact mul_nonneg (P.sign _ hx).le (mul_self_nonneg _)

theorem positive_at (x : Point) (h : eval x P.w ≠ 0) :
    0 < P.c * eval x (l*P.w*P.w) := by
  rw [map_mul,map_mul,mul_assoc (eval x l),← mul_assoc]
  exact mul_pos (P.sign _ h) (mul_self_pos.mpr h)

theorem seen (d : Cap.Density Ω) (z : Ω) :
    0 ≤ P.c * Cap.smear (Cap.charge d z) (l*P.w*P.w) := by
  change 0 ≤ P.c * ∫ x, Cap.sample _ x * (Cap.charge d z).f x ∂Cap.ν
  rw [← integral_const_mul]
  apply integral_nonneg_of_ae
  filter_upwards [(Cap.charge d z).pos] with x hx
  rw [← mul_assoc]
  exact mul_nonneg (sign_at P _) hx

theorem no_charge (d : Cap.Density Ω) (z : Ω)
    (hz : P.c * Cap.smear (Cap.charge d z) (l*P.w*P.w) = 0) :
    ∀ᵐ y ∂Cap.ν, Cap.sample P.w y ≠ 0 → d.v z y = 0 := by
  have hn : ∀ᵐ x ∂Cap.ν, 0 ≤ P.c * (Cap.sample (l*P.w*P.w) x * (Cap.charge d z).f x) := by
    filter_upwards [(Cap.charge d z).pos] with x hx
    rw [← mul_assoc]
    exact mul_nonneg (sign_at P _) hx
  change P.c * (∫ x, Cap.sample _ x * (Cap.charge d z).f x ∂Cap.ν) = 0 at hz
  rw [← integral_const_mul,integral_eq_zero_iff_of_nonneg_ae hn
    (((Cap.charge d z).integrable (l*P.w*P.w)).const_mul P.c)] at hz
  filter_upwards [hz,d.nn z] with x hx he ha
  change P.c * (Cap.sample _ x * Cap.c (d.v z x)) = 0 at hx
  rw [← mul_assoc] at hx
  exact (Cap.c_zero he).mp ((mul_eq_zero.mp hx).resolve_left (positive_at P _ ha).ne')
#print axioms sign_at
#print axioms positive_at
#print axioms seen
#print axioms no_charge

end ADM.LapseShell.Dual

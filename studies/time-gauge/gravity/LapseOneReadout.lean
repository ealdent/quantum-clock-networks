import LapseOneLower
import TorusMotionNorm

/-! # The operator bound and linearity of a bounded field reading -/
noncomputable section
namespace ADM.LapseShell.One
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory
set_option maxRecDepth 3500
open Torus TorusSpace
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {s : Study R (Torus.State μ F)} {a d : Ω → ℝ} {l p : R} {c : ℝ}

open Quantum.JetWard.Regulated (Jets jet)
open Quantum.Motion (L L_mono L_sq L_one L_smul)
variable {A : Ω → R →ₗ[ℝ] ℝ}
/-- Bounded multipliers smeared against real smooth tests. The
hypothesis is pointwise in p and x, with no common null set needed. -/
structure Readout (s : Study R (Torus.State μ F)) (A : Ω → R →ₗ[ℝ] ℝ) : Prop where
  action : ∀ p x, ∀ᵐ z ∂μ, (s.F p x) z = (A z p : ℂ) • x z
  cs : ∀ z p, (A z p)^2 ≤ avg (p*p)

theorem test_volume_sq {δ : ℝ} (hδ : 0 ≤ δ) (hp : ∀ x, |eval x p| ≤ δ) :
    avg (p*p) ≤ δ^2 := by
  rw [← L_sq]
  apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
  calc
    L p ≤ L (δ • (1:R)) := L_mono (fun x => by
      simpa only [map_smul,map_one,smul_eq_mul,mul_one,abs_of_nonneg hδ] using hp x)
    _ = δ := by rw [L_smul,L_one,mul_one,abs_of_nonneg hδ]

theorem test_eval {δ : ℝ} (hp : Jets 0 δ p) (x : Point) : |eval x p| ≤ δ := by
  simpa only [jet,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hp 0 le_rfl x

variable (h : Readout s A)
include h

theorem Readout.add (p q : R) (x : Torus.State μ F) : s.F (p+q) x = s.F p x + s.F q x := by
  apply Lp.ext
  filter_upwards [h.action p x,h.action q x,h.action (p+q) x,
    Lp.coeFn_add (s.F p x) (s.F q x)] with z hp hq hr he
  simp only [hr,he,Pi.add_apply,hp,hq,map_add,Complex.ofReal_add,add_smul]

theorem Readout.scale (c : ℝ) (p : R) (x : Torus.State μ F) :
    s.F (c • p) x = c • s.F p x := by
  apply Lp.ext
  filter_upwards [h.action p x,h.action (c • p) x,Lp.coeFn_smul c (s.F p x)] with z hp hr he
  simp only [hr,he,Pi.smul_apply,hp,map_smul,smul_eq_mul,Complex.ofReal_mul,
    mul_smul,Complex.coe_smul]

theorem Readout.norm (x : Torus.State μ F) {δ : ℝ} (hδ : 0 ≤ δ)
    (hp : ∀ y, |eval y p| ≤ δ) : ‖s.F p x‖ ≤ δ * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← rho_norm,← rho_norm,← integral_const_mul]
  apply integral_mono_ae (rho_int _) ((rho_int x).const_mul _)
  filter_upwards [rho_weight (h.action p x)] with z hz
  rw [hz]
  exact mul_le_mul_of_nonneg_right ((h.cs z p).trans (test_volume_sq hδ hp)) (sq_nonneg _)
#print axioms test_volume_sq
#print axioms test_eval
#print axioms Readout.add
#print axioms Readout.scale
#print axioms Readout.norm

end ADM.LapseShell.One

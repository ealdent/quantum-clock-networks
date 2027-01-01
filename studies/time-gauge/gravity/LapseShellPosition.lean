import LapseShellWeak
import Mathlib.MeasureTheory.Function.L2Space

/-! # Actual square-integrable states and position multipliers

The sample space, measure and internal Hilbert space are arbitrary.
There are no assumptions on the distribution of spatial frequencies.
-/
noncomputable section
namespace ADM.LapseShell
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000
open TorusSpace Quantum Quantum.LocalHessian
open Quantum.LatticeTT (mean_product d_sine d_cosine phase_quarter)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
namespace Torus
open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

abbrev State (μ : Measure Ω) (F : Type) [NormedAddCommGroup F] := Lp F 2 μ

def ρ (x : State μ F) (z : Ω) := ‖x z‖^2

theorem rho_int (x : State μ F) : Integrable (ρ x) μ := by
  have he : ρ x = fun z => (⟪x z,x z⟫_ℂ).re :=
    funext fun z => (inner_self_eq_norm_sq (𝕜:=ℂ) (x z)).symm
  rw [he]
  exact (L2.integrable_inner (𝕜:=ℂ) x x).re

theorem rho_norm (x : State μ F) : (∫ z, ρ x z ∂μ) = ‖x‖^2 := by
  have he : ρ x = fun z => (⟪x z,x z⟫_ℂ).re :=
    funext fun z => (inner_self_eq_norm_sq (𝕜:=ℂ) (x z)).symm
  rw [he,←show (⟪x,x⟫_ℂ).re = ‖x‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) x,L2.inner_def]
  exact integral_re (L2.integrable_inner (𝕜:=ℂ) x x)

theorem rho_weight {x y : State μ F} {a : Ω → ℝ}
    (h : ∀ᵐ z ∂μ, y z = (a z:ℂ) • x z) :
    ρ y =ᵐ[μ] fun z => (a z)^2 * ρ x z := by
  filter_upwards [h] with z hz
  rw [ρ,ρ,hz,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

variable {u : Study R (State μ F)} {v : Ω → Volume} {m : Ω → Flux}

/-- Only F_p ψ and F_p H_N ψ are involved. The moment on H_N ψ below
can instead be replaced by the uniform bound Study.Bounded. -/
structure Position (u : Study R (State μ F)) (v : Ω → Volume) : Prop where
  mark : ∀ p, ∀ᵐ z ∂μ, (u.F p u.ψ.val) z = ((v z).A p:ℂ) • u.ψ.val z
  back : ∀ N, Study.Pulse modes N → ∀ p,
    ∀ᵐ z ∂μ, (u.base N p) z = ((v z).A p:ℂ) • u.H N u.ψ z

namespace Position

theorem mass (h : Position u v)
    (hv : Integrable (fun z => (v z).bound^2 * ρ u.ψ.val z) μ) :
    (u.table modes).Mass 0 := by
  let f (k : Index 3) (z : Ω) :=
    ((v z).A (modes.c k)^2 + (v z).A (modes.s k)^2) * ρ u.ψ.val z
  have he (k : Index 3) : f k =ᵐ[μ]
      fun z => ρ (u.F (modes.c k) u.ψ.val) z + ρ (u.F (modes.s k) u.ψ.val) z := by
    filter_upwards [rho_weight (h.mark (modes.c k)),rho_weight (h.mark (modes.s k))] with z h₁ h₂
    simp only [f,h₁,h₂,add_mul]
  have hf (k : Index 3) : Integrable (f k) μ :=
    ((rho_int _).add (rho_int _)).congr (he k).symm
  have hu (k : Index 3) : height k ^ 0 * power ((u.table modes).mark k) =
      ∫ z, f k z ∂μ := by
    rw [integral_congr_ae (he k),integral_add (rho_int _) (rho_int _),rho_norm,rho_norm,
      pow_zero,one_mul]
    rfl
  unfold Array.Mass
  apply summable_of_sum_le (c:=∫ z, 2*((v z).bound^2 * ρ u.ψ.val z) ∂μ)
  · intro k
    exact mul_nonneg (pow_nonneg (height_pos k).le 0) (power_nonneg _)
  intro s
  simp_rw [hu]
  rw [←integral_finset_sum s (f:=f) (fun k _ => hf k)]
  refine integral_mono_of_nonneg ?_ (hv.const_mul _) ?_
  · exact Eventually.of_forall fun z => Finset.sum_nonneg fun k _ =>
      mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  · refine Eventually.of_forall fun z => ?_
    simp only [f,←Finset.sum_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right ((v z).modes_bound s) (sq_nonneg _)

theorem base_bound (h : Position u v)
    (hv : ∀ N, Study.Pulse modes N →
      Integrable (fun z => (v z).bound^2 * ρ (u.H N u.ψ) z) μ) :
    ∃ R, u.Bounded modes R := by
  apply Study.bounded
  intro N hN
  refine ⟨Real.sqrt (∫ z, (v z).bound^2 * ρ (u.H N u.ψ) z ∂μ),?_⟩
  intro k p hp
  apply Real.le_sqrt_of_sq_le
  rw [←rho_norm,integral_congr_ae (rho_weight (h.back N hN p))]
  refine integral_mono_of_nonneg (Eventually.of_forall fun z =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hv N hN) (Eventually.of_forall fun z => ?_)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ((v z).entry hp) 2

end Position
end Torus
#print axioms Torus.Position.mass
#print axioms Torus.Position.base_bound
end ADM.LapseShell

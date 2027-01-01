import ConeObservationCauchy
import ConeObservationGrowth

/-! # Bounded position observations at every finite log-volume time

Take a second solution with terminal value zero and terminal velocity
equal to the observed field. Both its terminal energy and its charge
against the original solution then equal the observed L² mass.
The initial charge estimate and the two-sided growth bound close
without controlling spatial derivatives of the original initial data.
-/
noncomputable section
namespace ADM.Cone.KG.Observe
open MeasureTheory Set Filter
open scoped Interval Topology RealInnerProductSpace ContDiff
set_option maxHeartbeats 850000

def constant (κ t : ℝ) := factor κ * Real.exp (3 * |t|)

theorem constant_pos (κ t : ℝ) : 0 < constant κ t := mul_pos (factor_pos κ) (Real.exp_pos _)

variable {κ v : ℝ} {U : ℝ × ℝ → ℝ} {f g : Field}

theorem terminal_energy {t : ℝ} (v : ℝ) (U : ℝ × ℝ → ℝ)
    (h₀ : ∀ x : ℝ, g (t,x) = 0) (h₁ : ∀ x : ℝ, dt g (t,x) = f (t,x)) :
    energy v U g t = ∫ x : ℝ, ‖f (t,x)‖^2 := by
  simp [energy, level, h₀, h₁, dx]

theorem terminal_charge {t : ℝ} (h₀ : ∀ x : ℝ, g (t,x) = 0)
    (h₁ : ∀ x : ℝ, dt g (t,x) = f (t,x)) :
    ‖charge f g t‖ = ∫ x : ℝ, ‖f (t,x)‖^2 := by
  have h : 0 ≤ ∫ x : ℝ, ‖f (t,x)‖^2 := integral_nonneg fun _ => sq_nonneg _
  simp only [charge, density, h₀, h₁, mul_zero, sub_zero]
  rw [self_integral (fun x => f (t,x)), Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h]

theorem observation_bound (hv : v ≠ 0) (hu : Regular U)
    (hf : Solves v U f) (hi : Initial κ f) (t : ℝ) :
    (∫ x : ℝ, ‖f (t,x)‖^2) ≤ constant κ t * (∫ x : ℝ, ‖f (0,x)‖^2) := by
  obtain ⟨g,hg,h₀,h₁⟩ := dual_solution hv hu.smooth hf t
  have hd := constant_pos κ t
  have hc := charge_bound hu hf hi hg hd.le
  rw [conserved hf hg 0 t, terminal_charge h₀ h₁] at hc
  have he := mul_le_mul_of_nonneg_left (energy_growth hu hg t) (factor_pos κ).le
  rw [terminal_energy v U h₀ h₁, ← mul_assoc, ← constant] at he
  apply le_of_mul_le_mul_left _ hd
  linarith only [hc, he]

theorem observation_bound_quarter (hv : 0 < v) (hu : ContDiff ℝ 1 U)
    (hl : ∀ p, -(1:ℝ)/4 ≤ U p)
    (hd : ∀ t x, |deriv (fun u => U (u,x)) t| ≤ 2 * (U (t,x)+1))
    (hf : Solves v U f) (hi : Initial κ f) (t : ℝ) :
    (∫ x : ℝ, ‖f (t,x)‖^2) ≤ constant κ t * (∫ x : ℝ, ‖f (0,x)‖^2) :=
  observation_bound hv.ne' ⟨hu, fun p => by linarith only [hl p], hd⟩ hf hi t

#print axioms constant_pos
#print axioms terminal_energy
#print axioms terminal_charge
#print axioms observation_bound
#print axioms observation_bound_quarter
end ADM.Cone.KG.Observe

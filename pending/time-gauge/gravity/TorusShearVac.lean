import TorusShearVacGeometry
import TorusShearVacParity
import TorusShearVacWeights

/-! # One neutral shear at fixed spatial cutoff

The series of the actual pure creation coefficients has finite, positive
holomorphic radius. Its normalized matrix entries escape all exponential
bounds even after discarding every odd number state and every wave mode.
-/
noncomputable section
namespace ADM.Quantum.TorusShearVac
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open TorusModuli (Input Inside Chart Hom)
open TorusQuantum (Width Mode Occ)
open Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {S : Finset Site} {c s r x y : ℝ}

theorem momentum_axis (u : TorusModuli.Chart S s c)
    (h : Inside s u.t ((r,0,0) : Input S)) :
    ∀ᶠ y : ℝ in 𝓝 0, u.H (line S r 0 y) = 3*c/2 * coupling c r *
      (Real.sqrt (1 + 4/3 * (y/coupling c r)^2) - 1) := by
  have ht : Tendsto (fun y : ℝ => ((0,y) : ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually (reduced_germ u h)] with y hy
  change u.H (line S r 0 y) = reduced c r 0 y at hy
  rw [hy,reduced,root_axis,G]
  ring

open ScaleTT (Frame)
variable (b : Frame) (ρ : Width) (hc : c ≠ 0) (S : Finset Site) (r : ℝ)

theorem finite_radius :
    0 < (series b ρ hc S r).radius ∧
    (series b ρ hc S r).radius ≤ ENNReal.ofReal (2*ρ.val/b.unit) ∧
    (series b ρ hc S r).radius < ⊤ :=
  ⟨positive_radius b ρ hc S r,radius_le b ρ hc S r,
    (radius_le b ρ hc S r).trans_lt ENNReal.ofReal_lt_top⟩

theorem even_escape (B : ℝ) {A : ℝ} (hA : 0 < A) :
    ∃ᶠ n : ℕ in atTop, Even n ∧ B * A^n < ‖amplitude b ρ hc S r n‖ := by
  refine (superexponential b ρ hc S r |B| hA).mono fun n hn => ?_
  refine ⟨?_,lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hn⟩
  rcases Nat.even_or_odd n with he|ho
  · exact he
  · rw [amplitude_odd b ρ hc S r ho,norm_zero] at hn
    exact (hn.not_ge (by positivity)).elim

#print axioms momentum_axis
#print axioms finite_radius
#print axioms even_escape
#print axioms no_relative_bound
#print axioms divergent_speed
#print axioms no_tangent

end ADM.Quantum.TorusShearVac

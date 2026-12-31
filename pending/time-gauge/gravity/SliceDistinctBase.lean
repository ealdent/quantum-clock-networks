import TorusMotionLaunch
import TorusHomogeneousRelabel

/-! # Arbitrarily small Einstein launches with separated initial shear rates -/
noncomputable section
namespace ADM.Slice.Distinct
open Filter Set Quantum
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.TorusAtlas.Homogeneous
open Quantum.Motion (Launch launch)
open Quantum.Motion.Readout (pointer speed speed_pos)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000

variable {s c a δ p T ε p₁ T₁ ε₁ p₂ T₂ ε₂ r t : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ γ₁ γ₂ : ℝ → TorusAtlas.State}

open Quantum.TorusAtlas.Clip.Universal (direction force_deriv center_value)

theorem speed_zero (u : Atlas s c) (j : Fin 5) : initialSpeed u j 0 = 0 := by
  rw [initialSpeed,datum_zero,Atlas.velocity,
    ← show direction j = (0,0,TorusAtlas.shearUnit j) from rfl,zero_gradient,mul_zero]

/-- Derivative with respect to the canonical momentum itself, on either branch. -/
theorem speed_derivative (u : Atlas s c) (j : Fin 5) :
    HasDerivAt (initialSpeed u j) ((-4/c) * (2 * Real.exp (-(3*s)))) 0 := by
  have hd := (force_deriv u j (s,0,0) 0 (by simpa using u.near.self_of_nhds)).const_mul (-4/c)
  simp only [zero_smul,add_zero,center_value] at hd
  exact hd

/-- Make the kick and its positive initial speed independently small. -/
theorem slow_launch (w : Window u a) (j : Fin 5) (hδ : 0 < δ) {ν : ℝ} (hν : 0 < ν) :
    ∃ p T ε γ, ∃ _q : Launch u a j p T ε γ, |p| < δ ∧ initialSpeed u j p < ν := by
  have hf : ∀ᶠ p in 𝓝 (0:ℝ), initialSpeed u j p < ν :=
    (speed_derivative u j).continuousAt.eventually
      (gt_mem_nhds (by rwa [speed_zero] : initialSpeed u j 0 < ν))
  obtain ⟨d,hd,hsmall⟩ := Metric.mem_nhds_iff.mp hf
  obtain ⟨p,T,ε,γ,hp,q⟩ := launch w j (lt_min hδ hd)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hp
  exact ⟨p,T,ε,γ,q,h₁,hsmall (show p ∈ Metric.ball (0:ℝ) d by
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using h₂)⟩

/-- First launch fast, second launch slow, with the same marked shear slot. -/
def Separated (_q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (_q₂ : Launch u a j p₂ T₂ ε₂ γ₂) : Prop :=
  initialSpeed u j p₂ < initialSpeed u j p₁ / 8

theorem launches (w : Window u a) (j : Fin 5) (hδ : 0 < δ) :
    ∃ p₁ T₁ ε₁ γ₁ p₂ T₂ ε₂ γ₂, ∃ q₁ : Launch u a j p₁ T₁ ε₁ γ₁,
      ∃ q₂ : Launch u a j p₂ T₂ ε₂ γ₂,
        |p₁| < δ ∧ |p₂| < |p₁| ∧ Separated q₁ q₂ := by
  obtain ⟨p₁,T₁,ε₁,γ₁,h₁,q₁⟩ := launch w j hδ
  obtain ⟨p₂,T₂,ε₂,γ₂,q₂,h₂,h⟩ := slow_launch w j (abs_pos.mpr q₁.nonzero)
    (div_pos q₁.clock.forward (by norm_num : (0:ℝ) < 8))
  exact ⟨p₁,T₁,ε₁,γ₁,p₂,T₂,ε₂,γ₂,q₁,q₂,h₁,h₂,h⟩

#print axioms speed_zero
#print axioms speed_derivative
#print axioms slow_launch
#print axioms launches
end ADM.Slice.Distinct

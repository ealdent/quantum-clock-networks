import SliceDistinctBase

/-! # Identical initial spatial configurations with different ADM momentum -/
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

variable {q₁ : Launch u a j p₁ T₁ ε₁ γ₁} {q₂ : Launch u a j p₂ T₂ ε₂ γ₂}

open TorusSpace

theorem kicks_ne (h : Separated q₁ q₂) : p₁ ≠ p₂ := by
  intro he
  unfold Separated at h
  rw [← he] at h
  linarith only [h,q₁.clock.forward]

theorem same_metric (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂) :
    u.q (γ₁ 0) = u.q (γ₂ 0) := by
  rw [u.decoded_metric (q₁.clock.inside 0 q₁.clock.start),
    u.decoded_metric (q₂.clock.inside 0 q₂.clock.start),q₁.clock.initial,q₂.clock.initial,
    datum_eq,datum_eq]

theorem same_start (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂) :
    u.z (γ₁ 0) = u.z (γ₂ 0) := by
  apply Subtype.ext
  rw [← data_eq (u.z (γ₁ 0)),← data_eq (u.z (γ₂ 0))]
  apply congrArg pack
  exact Prod.ext (same_metric q₁ q₂) ((u.phi _).trans (u.phi _).symm)

theorem initial_momentum (q : Launch u a j p T ε γ) :
    avg (pair (TorusModuli.basis j) (u.P (γ 0))) = Real.exp (-(2*s)) * p := by
  rw [u.readHom (q.clock.inside 0 q.clock.start),q.clock.initial,datum_momentum,datum_eq]

/-- The original ADM momentum includes the common volume term. -/
theorem different_momentum (h : Separated q₁ q₂) :
    (u.W (γ₁ 0)).P ≠ (u.W (γ₂ 0)).P := by
  intro he
  change c • (volumeCovector (u.z (γ₁ 0)) 1).1 + u.P (γ₁ 0) =
    c • (volumeCovector (u.z (γ₂ 0)) 1).1 + u.P (γ₂ 0) at he
  rw [same_start q₁ q₂] at he
  have hp := initial_momentum q₁
  have hm : u.P (γ₁ 0) = u.P (γ₂ 0) := by
    funext k l
    apply eval_ext
    intro x
    have hkl := congrArg (fun M : Tensor R => eval x (M k l)) he
    simp only [Pi.add_apply,map_add] at hkl
    exact add_left_cancel hkl
  rw [hm,initial_momentum q₂] at hp
  exact kicks_ne h (mul_left_cancel₀ (Real.exp_pos _).ne' hp.symm)

/-- Both launched states obey the vacuum constraints on their full intervals. -/
theorem common_vacuum (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)
    (hr : |r| ≤ T₁) (ht : |t| ≤ T₂) :
    LatticeExact.Vacuum c (u.z (γ₁ r)) (u.W (γ₁ r)) ∧
      LatticeExact.Vacuum c (u.z (γ₂ t)) (u.W (γ₂ t)) :=
  ⟨q₁.clock.vacuum (q₁.inside hr), q₂.clock.vacuum (q₂.inside ht)⟩

#print axioms kicks_ne
#print axioms same_metric
#print axioms same_start
#print axioms initial_momentum
#print axioms different_momentum
#print axioms common_vacuum
end ADM.Slice.Distinct

import SlicePenaltyShear

/-! # Exact and approximate dilations of the neutral-space Einstein shear -/
noncomputable section
namespace ADM.Slice.Penalty
open Set Filter MeasureTheory
open scoped Topology
open Quantum
open Quantum.TorusAtlas (Atlas)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.Motion (Launch WaveBounds)
open Quantum.Motion.Readout (meter speed speed_pos contraction)
open Quantum.Sharp.Free (path)
open Quantum.AntiWick.Infinite (neutral)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1300000

variable {s c a T ε p t h : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → TorusAtlas.State} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}
universe b

/-- An approximation cost of order h, uniform on the entire closed
window. The common constants and threshold are chosen before the
dilation, its geometry and the isometry. Exact matching also forces the
rate to match and gives a positive product of excess second moments. -/
theorem shear_window (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    ∃ δ > 0, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ {F : Type b} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        {G : Pair.Field F} {g : ℝ → X → Pair.Block F} {Y v : ℝ → Pair.Op F},
        (∀ᵐ y ∂volume.restrict (Ioo (-T) T), Fits G g y (Y y)) →
        (∀ y ∈ Icc (-T) T, HasDerivAt Y (v y) y) → ContinuousOn v (Icc (-T) T) →
        (∀ y ∈ Icc (-T) T, IsSelfAdjoint (Y y)) →
        ∀ J : ↥neutral →ₗᵢ[ℂ] F, ∀ t : ℝ, |t| ≤ T →
        δ*h ≤ cost J (Y t) (v t) (shear β ρ w j h t) (rate β ρ w j h t) ∧
        δ*h ≤ additive J (Y t) (v t) (shear β ρ w j h t) (rate β ρ w j h t) ∧
        ((∀ y ∈ Icc (-T) T, compress J (Y y) = shear β ρ w j h y) →
          compress J (v t) = rate β ρ w j h t ∧
          (margin w j p)^2*h^2/4 ≤ ‖intrinsic J (Y t)‖ * ‖intrinsic J (v t)‖) := by
  obtain ⟨M,hM,he⟩ := shear_floor q w hb β ρ
  refine ⟨price (margin w j p) M,div_pos (margin_pos q w) (by positivity),?_⟩
  filter_upwards [he] with h hq
  intro F _ _ _ G g Y v hf hd hv hy J t ht
  obtain ⟨h₁,h₂⟩ := hq.window_approx (G:=G) (g:=g) hf hd hv hy ht J
  exact ⟨h₁,h₂,fun hmatch => hq.window_exact (G:=G) (g:=g) hf hd hv hy hmatch ht⟩

/-- An arbitrary set of exact, differentiable, subcritical matches is
countable. In particular, one of the two intrinsic noises cannot vanish
at every point of an uncountable matching set. -/
theorem shear_exclusion (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ {F : Type b} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        {G : Pair.Field F} {g : ℝ → X → Pair.Block F} {Y : ℝ → Pair.Op F}
        (J : ↥neutral →ₗᵢ[ℂ] F) (S : Set ℝ),
        (∀ t ∈ S, |t| ≤ T) → (∀ t ∈ S, Fits G g t (Y t)) →
        (∀ t ∈ S, DifferentiableAt ℝ Y t) → (∀ t ∈ S, IsSelfAdjoint (Y t)) →
        (∀ t ∈ S, compress J (Y t) = shear β ρ w j h t) →
        (∀ t ∈ S, ‖intrinsic J (Y t)‖ * ‖intrinsic J (deriv Y t)‖ <
          (margin w j p)^2*h^2/4) → S.Countable := by
  obtain ⟨M,_,he⟩ := shear_floor q w hb β ρ
  filter_upwards [he] with h hq
  intro F _ _ _ G g Y J S hS hf hd hy hmatch hc
  exact hq.subcritical (G:=G) (g:=g) hS hf hd hy hmatch hc

#print axioms shear_window
#print axioms shear_exclusion
end ADM.Slice.Penalty

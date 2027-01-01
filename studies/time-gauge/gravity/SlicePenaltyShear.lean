import SlicePenaltyInterval
import SliceSpeed

/-! # Uniform small-Planck estimates for the actual neutral-space shear -/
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
set_option maxHeartbeats 490000
set_option maxRecDepth 4096

variable {s c a T ε p t h : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → TorusAtlas.State} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}

/-- The target is the bounded detector in the actual Heisenberg path. -/
def shear (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (j : Fin 5) (h : ℝ) : ℝ → Pair.Op ↥neutral :=
  view (path β ρ w h) h (meter a ρ j h)

/-- The exact operator-norm rate of the target. -/
def rate (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (j : Fin 5) (h : ℝ) : ℝ → Pair.Op ↥neutral :=
  velocity (path β ρ w h) h (meter a ρ j h)

/-- The geometric lower coefficient is independent of the wave frame,
the shear width, the Planck parameter and all dilation data. -/
def margin (w : Window u a) (j : Fin 5) (p : ℝ) : ℝ :=
  (speed u a j p / 2)^2 / (2 * pathPrice w)

theorem margin_pos (q : Launch u a j p T ε γ) (w : Window u a) :
    0 < margin w j p :=
  div_pos (pow_pos (half_pos (speed_pos w.pos q.clock)) 2)
    (mul_pos (by norm_num) (pathPrice_pos w))

private theorem floor_of_path {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [CompleteSpace D] (A : TorusUnitary.Path D) (B : D →L[ℂ] D)
    {M L C : ℝ} (hT : 0 < T) (hh : 0 < h) (hM : 0 < M) (hL : 0 < L) (hC : 0 < C)
    (ha : ∀ t, ‖A.H t‖ ≤ C) (hb : IsSelfAdjoint B) (hn : ‖B‖ ≤ 1)
    (hc : ∀ t, ‖velocity A h B t‖ ≤ M) (hl : ∀ t : ℝ, |t| ≤ T → L ≤ ‖velocity A h B t‖) :
    Floor T (L^2/(2*C)) M h (view A h B) (velocity A h B) := by
  refine ⟨hT,by positivity,hM,hh,view_deriv A h B,?_,fun t _ => hc t,?_⟩
  · intro t _
    rwa [view_norm]
  · intro t ht
    rw [div_mul_eq_mul_div,mul_comm (L^2),div_le_iff₀' (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le (hl t ht) 2) hh.le).trans
      ((velocity_bound A hh hb t).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ha t) (by norm_num)) (norm_nonneg _)))

/-- One velocity cap and one small-h threshold for all times and all
larger Hilbert spaces. The cap and threshold may depend on the frame
and on the choice of shear width. -/
theorem shear_floor (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    ∃ M > 0, ∀ᶠ h : ℝ in 𝓝[>] 0,
      Floor T (margin w j p) M h (shear β ρ w j h) (rate β ρ w j h) := by
  obtain ⟨M,hM,hm⟩ := meter_velocity_bound β ρ w j
  refine ⟨M,hM,?_⟩
  filter_upwards [self_mem_nhdsWithin,speed_exact q w hb β ρ] with h hh he
  exact floor_of_path (path β ρ w h) (meter a ρ j h) q.duration hh hM
    (half_pos (speed_pos w.pos q.clock)) (pathPrice_pos w) (path_bound β ρ w h)
    (Motion.Readout.hermitian a ρ j h) (contraction a ρ j h) (hm h hh)
    (fun t ht => (he t ht).1)

#print axioms margin_pos
#print axioms shear_floor
end ADM.Slice.Penalty

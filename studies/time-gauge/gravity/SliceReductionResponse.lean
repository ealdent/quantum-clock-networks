import SliceReductionCubic
import SliceRestart

/-! # The response criterion for the reduced vacuum metric -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Reduction
open scoped InnerProduct Real
open ContinuousLinearMap Pair LocalAction.Torus
variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {J : E →ₗᵢ[ℂ] F} {T : X → (F →ₗᵢ[ℂ] F)}

variable {G : ℝ → X → Op E} {c D : ℝ}

/-- Linear response in the physical commutator on an interval. -/
structure Response (G : ℝ → X → Op E) (c D : ℝ) : Prop where
  pos : 0 < c
  interval : 0 < D
  lower : ∀ r t : ℝ, |r| ≤ D → |t| ≤ D → ∀ x y,
    c * |t-r| ≤ ‖G r x * G t y - G t y * G r x‖

open Quantum
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Motion (WaveBounds)
open AntiWick.Infinite (neutral Space End)
open NeutralPoint (evolved)
variable {s c₀ a : ℝ} {u : Atlas s c₀}

/-- Instantiated with the same spatial 01 entry at every marked event. -/
theorem response (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame)
    (ρ : TorusQuantum.Width) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      Response (fun t x => evolved β ρ w h t x 0 1) (C*h) D := by
  obtain ⟨C,hC,D,hD,he⟩ := Restart.entry_uniform w hb β ρ
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [self_mem_nhdsWithin,he] with h hh hq
  exact ⟨mul_pos hC hh,hD,hq⟩

omit [CompleteSpace E] in
theorem Response.distinct (g : Response G c D) {r t : ℝ} (hr : |r| ≤ D)
    (ht : |t| ≤ D) (hne : r ≠ t) (x y : X) :
    ¬ Commute (G r x) (G t y) := by
  intro he
  have hh := g.lower _ _ hr ht x y
  rw [he.eq, sub_self,norm_zero] at hh
  exact (mul_pos g.pos (abs_pos.mpr (sub_ne_zero.mpr hne.symm))).not_ge hh
#print axioms response
#print axioms Response.distinct

end Reduction

end ADM.Slice

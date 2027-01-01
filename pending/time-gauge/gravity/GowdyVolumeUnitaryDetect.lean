import GowdyVolumeUnitaryMove
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # Localization of the orthogonal complement and testing with two packets -/
noncomputable section
namespace ADM.Gowdy.VolumeUnitary
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCrossing
open VolumeChart VolumeCurrent
open scoped InnerProductSpace ENNReal
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A : Model E} (G : Factor A F) {x z : Kin E} {R : ℝ}

open scoped InnerProductSpace ComplexConjugate
open VolumeSpan (X Z at_launch at_volume modulate_ready f_true f_false g_true g_false first_ne second_ne)
open ArealFree (W)
variable {Y : Kin (Fibre E F)} {c : ℝ}

def image (c : ℝ) : Submodule ℂ (Kin (Fibre E F)) := LinearMap.range (chart G c).toLinearMap

theorem image_closed (c : ℝ) : IsClosed (image G c : Set (Kin (Fibre E F))) :=
  (chart G c).isometry.isClosedEmbedding.isClosed_range

theorem image_orthogonal (h : Y ∈ (image G c)ᗮ) (x : Kin E) :
    ∀ᵐ b : ℝ, ⟪Y b,chart G c x b⟫_ℂ = 0 := by
  have hi := L2.integrable_inner (𝕜 := ℂ) Y (chart G c x)
  apply hi.ae_eq_zero_of_forall_setIntegral_eq_zero
  intro S hS _
  rw [← ArealWindow.event_coefficient hS,intertwine]
  exact ((image G c).mem_orthogonal' Y).mp h _ ⟨(crossing A c).event hS x,rfl⟩

theorem orthogonal_trace (h : Y ∈ (image G c)ᗮ) (a : ℝ)
    (hR : 0 ≤ R) (hz : TimesK z x) (hx : Band R x) (hb : Band R z) :
    ∀ᵐ b : ℝ, ⟪(Y b).ofLp.1,VolumeChart.f A R a x b c⟫_ℂ +
      ⟪(Y b).ofLp.2,VolumeChart.g G R a z b c⟫_ℂ = 0 := by
  filter_upwards [image_orthogonal G h ((history A).U a 0 x),launch G a c hR hz hx hb]
    with b h₁ h₂
  rw [h₂] at h₁
  exact h₁

theorem orthogonal_packet (h : Y ∈ (image G c)ᗮ) (i : Bool) (e : E) :
    ∀ᵐ b : ℝ, ⟪(Y b).ofLp.1,VolumeChart.f A 1 b (X i e) b 0⟫_ℂ +
      ⟪(Y b).ofLp.2,VolumeChart.g G 1 b (Z i e) b 0⟫_ℂ = 0 := by
  have hh : ∀ᵐ b : ℝ, ∀ a r : ℚ, ⟪(Y b).ofLp.1,VolumeChart.f A 1 (a:ℝ)
        (W 0 (r:ℝ) (X i e)) b c⟫_ℂ +
      ⟪(Y b).ofLp.2,VolumeChart.g G 1 (a:ℝ) (W 0 (r:ℝ) (Z i e)) b c⟫_ℂ = 0 := by
    refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun r => ?_
    obtain ⟨ht,hx,hb,_⟩ := modulate_ready (r:ℝ) i e
    exact orthogonal_trace G h a zero_le_one ht hx hb
  filter_upwards [hh] with b hb
  exact at_launch G b _ _ (fun a => at_volume G a b c _ _ (hb a))

#print axioms image
#print axioms image_closed
#print axioms image_orthogonal
#print axioms orthogonal_trace
#print axioms orthogonal_packet

end ADM.Gowdy.VolumeUnitary

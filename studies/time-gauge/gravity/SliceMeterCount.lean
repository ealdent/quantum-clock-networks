import SliceFrozen
import SliceSpeed

/-! # Countably many possible exact fits, uniformly over metric candidates -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology InnerProductSpace
open Pair (Block Op)
open Quantum
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.Motion (Launch WaveBounds label)
open Quantum.Motion.Readout (meter pointer speed speed_pos)
open Quantum.Sharp.Free (path U_eq_packet)
open Quantum.AntiWick.Infinite (neutral)
open Quantum.AntiWick.Infinite.Packet (Initialized Localized)
open Quantum.Osgood (packetState expect)
open Quantum.TorusUnitary (Path)
attribute [local instance] Quantum.TorusUnitary.Path.realE
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1300000

variable {s c a T ε δ p r t h L : ℝ} {u : Atlas s c}
  {γ : ℝ → TorusAtlas.State} {j : Fin 5} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ψ : ℝ → ↥neutral}

private theorem countable_of_floor {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : Path E) (Y : Op E) {κ : ℝ} (hh : 0 < h) (hκ : 0 < κ)
    (he : ∀ t : ℝ, |t| ≤ T → κ*h ≤ ‖view A h Y t * velocity A h Y t -
      velocity A h Y t * view A h Y t‖)
    (G : Pair.Field E) (g : ℝ → X → Block E) :
    {t | |t| ≤ T ∧ Fits G g t (view A h Y t)}.Countable := by
  apply (Fits.countable G g (view A h Y) (velocity A h Y)).mono
  rintro t ⟨ht,hf⟩
  refine ⟨hf,view_deriv A h Y t,?_⟩
  intro hc
  have hm := he t ht
  rw [hc.eq,sub_self,norm_zero] at hm
  exact (mul_pos hκ hh).not_ge hm

/-- The h threshold precedes the choice of the spacetime fields.
The countable exceptional set itself can depend on the fields. -/
theorem meter_countable (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ (G : Pair.Field ↥neutral) (g : ℝ → X → Block ↥neutral),
      {t | |t| ≤ T ∧ Fits G g t (view (path β ρ w h) h (meter a ρ j h) t)}.Countable := by
  obtain ⟨κ,hκ,hu⟩ := speed_commutator q w hb
  filter_upwards [self_mem_nhdsWithin,hu β ρ] with h hh he G g
  exact countable_of_floor (path β ρ w h) (meter a ρ j h) hh hκ he G g

/-- Even selecting a different candidate on each slice from a countable
collection cannot cover uncountably many clock readings. -/
theorem meter_countable_family (q : Launch u a j p T ε γ)
    (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    {ι : Type*} [Countable ι] :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ (G : ι → Pair.Field ↥neutral) (g : ι → ℝ → X → Block ↥neutral),
      {t | |t| ≤ T ∧ ∃ i, Fits (G i) (g i) t
        (view (path β ρ w h) h (meter a ρ j h) t)}.Countable := by
  filter_upwards [meter_countable q w hb β ρ] with h he G g
  refine (countable_iUnion (fun i => he (G i) (g i))).mono ?_
  rintro t ⟨ht,i,hf⟩
  exact mem_iUnion.mpr ⟨i,ht,hf⟩

#print axioms meter_countable
#print axioms meter_countable_family

end ADM.Slice

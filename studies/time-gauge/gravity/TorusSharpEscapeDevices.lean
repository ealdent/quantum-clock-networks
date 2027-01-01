import TorusSharpRefined
import TorusSharpEscapeFlow

/-! # A fluctuation invisible below any prescribed norm bound -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (neutral physical_selfAdjoint)
open Osgood (Detector)
open NormalField (Op)
variable {a b k h : ℝ} {i : Fin 5}
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open Osgood (axis TimeContinuous measureOp clockK clock_regular atPlanck packetState)
open Motion (Input label)
open Motion.Moving (Segment)
open TorusUnitary (Path)
variable {c s T ε t : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {x y : ↥neutral}

open AntiWick.Infinite.Packet (Localized Initialized)
open Motion.Moving (Corresponds)
open Osgood (UniformZero Propagates)
variable {ψ : ℝ → ↥neutral} {γ : ℝ → Input} {F : ℝ → Detector}

open AntiWick.Infinite.Packet.Cost (Within)
variable {X Y : State} {f : ℝ → ℝ}

theorem escape_devices (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    {α : Labels} (hp : Localized α ψ) (T : ℝ) (R B : ℝ → ℝ) :
    ∃ z : ℝ → D, Localized α (fun h => j (z h)) ∧
      (∀ h > 0, WaveLe (j (z h)) (ψ h) ∧ ∀ t : ℝ,
        let v := packetState β ρ w (fun h => j (z h)) h t - packetState β ρ w ψ h t
        ‖v‖ ≤ h ∧ ∀ A : ↥neutral →L[ℂ] ↥neutral, ‖A‖ ≤ B h → ‖A v‖ ≤ h) ∧
      Unresolved T ρ R (packetState β ρ w (fun h => j (z h))) := by
  let δ := fun h => h/(1+|B h|)
  have hd (h : ℝ) (hh : 0 < h) : 0 < δ h := by unfold δ; positivity
  have hw (h : ℝ) (_hh : 0 < h) : (1+|B h|) * δ h = h :=
    mul_div_cancel₀ _ (by positivity)
  have hb (h : ℝ) (hh : 0 < h) : δ h ≤ h :=
    (le_mul_of_one_le_left (hd h hh).le (by simp : 1 ≤ 1+|B h|)).trans_eq (hw h hh)
  have ht : Tendsto δ (𝓝[>] 0) (𝓝 0) := by
    have he : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
    exact squeeze_zero' (he.mono fun h hh => (hd h hh).le)
      (he.mono hb) (show Tendsto id _ _ from nhdsWithin_le_nhds)
  obtain ⟨z,hz,he,hr⟩ := escape_flow_at β ρ w hp T R δ hd ht
  refine ⟨z,hz,fun h hh => ⟨(he h hh).1,fun t => ?_⟩,hr⟩
  dsimp only
  have hn := (he h hh).2 t
  refine ⟨hn.trans (hb h hh),fun A hA => (A.le_opNorm _).trans ?_⟩
  exact (mul_le_mul (hA.trans ((le_abs_self _).trans (by linarith : |B h| ≤ 1+|B h|)))
    hn (norm_nonneg _) (by positivity)).trans_eq (hw h hh)

#print axioms escape_devices

end ADM.Quantum.Sharp.Free

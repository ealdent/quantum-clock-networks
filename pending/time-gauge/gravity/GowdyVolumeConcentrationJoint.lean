import GowdyVolumeConcentrationAction
import GowdyVolumeCompared

/-! # Extraction with a real action and the maximal admissible subtraction -/
noncomputable section
namespace ADM.Gowdy.VolumeConcentration
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set VolumeProp VolumeInfluence VolumePhase
open scoped InnerProductSpace ComplexConjugate
variable {s t h : ℝ}

open VolumeSharp VolumeKernel VolumeGraph VolumeTrial
open Weyl (phase)
variable {N m : ℕ → ℕ} {δ η : ℕ → ℝ} {hbar : ℝ}
  [∀ i, NeZero (N i)] [∀ i, NeZero (m i)]

variable {φ : ℕ → ℕ} {F : Plane → ℝ} {K : Kernel} {f g d : ℝ → ℝ}

structure Coherent (N m : ℕ → ℕ) [∀ n, NeZero (N n)] [∀ n, NeZero (m n)]
    (δ η : ℕ → ℝ) (hbar : ℝ) (φ : ℕ → ℕ)
    (F : Plane → ℝ) (K : Kernel) (f g d : ℝ → ℝ) : Prop where
  compared : VolumeCompared.Joint N m δ η hbar φ F K f g
  pure : Pure K d
  pointwise : ∀ t, Tendsto (fun n =>
    impulse (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar t) atTop (𝓝 (d t))
  uniform : TendstoLocallyUniformly (fun n =>
    impulse (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar) d atTop

theorem identify (hr : Refines atTop N m δ (fun _ => hbar) (fun _ => 0))
    (hs : Separated N m δ η hbar) (hδ : ∀ n, 0 < δ n) (hη : ∀ n, 0 < η n)
    (hφ : StrictMono φ) (hj : VolumeCompared.Joint N m δ η hbar φ F K f g) :
    ∃ d, Coherent N m δ η hbar φ F K f g d := by
  letI : ∀ n, NeZero ((N ∘ φ) n) := fun n => inferInstanceAs (NeZero (N (φ n)))
  letI : ∀ n, NeZero ((m ∘ φ) n) := fun n => inferInstanceAs (NeZero (m (φ n)))
  obtain ⟨d,ht,hp⟩ := (hs.along hφ).pure (hr.sites.comp hφ.tendsto_atTop)
    (fun n => hδ (φ n)) (fun n => hη (φ n)) hj.observed.overlap
  exact ⟨d,hj,hp,ht,uniform_action (N := N ∘ φ) (m := m ∘ φ)
    (δ := δ ∘ φ) (η := η ∘ φ) (fun n => hδ _) (fun n => hη _) ht⟩

theorem extract_rotor (hr : Refines atTop N m δ (fun _ => hbar) (fun _ => 0))
    (hs : Separated N m δ η hbar) (hδ : ∀ n, 0 < δ n) (hη : ∀ n, 0 < η n) :
    ∃ (φ : ℕ → ℕ) (F : Plane → ℝ) (K : Kernel) (f g d : ℝ → ℝ),
      StrictMono φ ∧ Coherent N m δ η hbar φ F K f g d := by
  obtain ⟨φ,F,K,f,g,hφ,hj⟩ := VolumeCompared.extract_rotor hr hδ hη
  obtain ⟨d,hd⟩ := identify hr hs hδ hη hφ hj
  exact ⟨φ,F,K,f,g,d,hφ,hd⟩

#print axioms Coherent
#print axioms identify
#print axioms extract_rotor

end ADM.Gowdy.VolumeConcentration

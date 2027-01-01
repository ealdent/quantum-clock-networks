import GowdyVolumeSmoothLimit

/-! # Compactness of moving-coordinate speeds and their actions

The initial upper bound alone gives local uniform convergence on a
single subsequence for both quantities. The Hilbert space, vector,
signed scale, and split operators may all vary along the sequence.
-/

noncomputable section
namespace ADM.Gowdy.VolumeSmooth
open Filter Set VolumeProp VolumeConvex
open VolumePhase (μ action)
open scoped Topology InnerProductSpace NNReal
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

variable {D : ℝ}

section Family

variable {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
  [∀ i, CompleteSpace (E i)] (A : ∀ i, Model (E i)) {T V : ∀ i, E i →L[ℂ] E i}
  (v : ∀ i, E i) (s : ℕ → ℝ)

theorem extract (h : ∀ i, Split (A i) (T i) (V i))
    (hD : ∀ i, μ (A i) (v i) (s i) 0 ≤ D) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono φ ∧
      Limit D (fun i => μ (A (φ i)) (v (φ i)) (s (φ i))) g :=
  compact_speed (G := fun i => μ (A i) (v i) (s i))
    (fun i => μ_control (h i) (v i) (s i) (hD i))

theorem extract_eventually (h : ∀ i, Split (A i) (T i) (V i))
    (hD : ∀ᶠ i in atTop, μ (A i) (v i) (s i) 0 ≤ D) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono φ ∧
      Limit D (fun i => μ (A (φ i)) (v (φ i)) (s (φ i))) g :=
  compact_eventually (G := fun i => μ (A i) (v i) (s i))
    (hD.mono fun i hi => μ_control (h i) (v i) (s i) hi)

theorem Limit.actions {g : ℝ → ℝ} (h : Limit D (fun i => μ (A i) (v i) (s i)) g) :
    TendstoLocallyUniformly (fun i => action (A i) (v i) (s i)) (VolumeFloor.primitive g) atTop :=
  h.action_uniform

end Family

open VolumeRotor (lattice)
open VolumeGraph (fixed)
open VolumeMoving (physical physicalSplit)

variable {N m : ℕ → ℕ} [∀ i, NeZero (N i)] [∀ i, NeZero (m i)]
  {δ η hbar : ℕ → ℝ}

local notation "L" => fun i => lattice (N i) (m i) (δ i) (η i) (hbar i)

variable (v : ∀ i, fixed (lattice (N i) (m i) (δ i) (η i) (hbar i)))

theorem extract_rotor (hD : ∀ i, μ (physical (L i)) (v i) (N i:ℝ) 0 ≤ D) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono φ ∧
      Limit D (fun i => μ (physical (L (φ i))) (v (φ i)) (N (φ i):ℝ)) g :=
  compact_speed (G := fun i => μ (physical (L i)) (v i) (N i:ℝ))
    (fun i => μ_control (physicalSplit (L i)) (v i) (N i:ℝ) (hD i))

theorem extract_rotor_eventually
    (hD : ∀ᶠ i in atTop, μ (physical (L i)) (v i) (N i:ℝ) 0 ≤ D) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono φ ∧
      Limit D (fun i => μ (physical (L (φ i))) (v (φ i)) (N (φ i):ℝ)) g :=
  compact_eventually (G := fun i => μ (physical (L i)) (v i) (N i:ℝ))
    (hD.mono fun i hi => μ_control (physicalSplit (L i)) (v i) (N i:ℝ) hi)

#print axioms extract
#print axioms extract_eventually
#print axioms Limit.actions
#print axioms extract_rotor
#print axioms extract_rotor_eventually

end ADM.Gowdy.VolumeSmooth

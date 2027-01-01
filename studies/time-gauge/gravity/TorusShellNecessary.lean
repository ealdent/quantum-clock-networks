import TorusShellEntropy

/-! # Necessary exponential-sum criterion for arbitrary growing sections -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Shell
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


open TorusAtlas.Clip
open LatticeCharge (idx)
open LatticeAtlas (envelope envelope_pos)
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)


variable {B : ℝ → ScaleTT.Frame} {W : ℝ → TorusQuantum.Width} {J : ℝ → Finset Site}
variable {ψ : ℝ → ↥neutral} {q p : ℝ → Slots}

/-- The ordinary probability formulation of convergence to the reference
up to a common translation, in the chart's normalized block metric. -/
def Tracks (B : ℝ → ScaleTT.Frame) (W : ℝ → TorusQuantum.Width)
    (ψ : ℝ → ↥neutral) (J : ℝ → Finset Site) (q p : ℝ → Slots) : Prop :=
  ∀ R > 0, Tendsto (fun h => physical (ψ h) h
    (orbitTest (B h) (W h) (J h) R (q h) (p h))) (𝓝[>] 0) (𝓝 1)

/-- Uniform decay at high sites only, with a finite uniform amplitude cap
for the possible exceptions. No rate of decay is required. -/
structure Fading (q p : ℝ → Slots) : Prop where
  bounded : ∃ A > 0, ∀ h > 0, ∀ i, sqLength ((q h).2 i) ≤ A^2 ∧ sqLength ((p h).2 i) ≤ A^2
  tail : ∀ A > 0, ∃ D : Finset Site, ∀ h > 0, ∀ i ∉ D,
    sqLength ((q h).2 i) ≤ A^2 ∧ sqLength ((p h).2 i) ≤ A^2

def Criterion (B : ℝ → ScaleTT.Frame) (J : ℝ → Finset Site) :=
  ∀ η > 0, Tendsto (fun h => total (B h) h η (J h)) (𝓝[>] 0) (𝓝 0)

theorem Tracks.section (ht : Tracks B W ψ J q p) (hu : ∀ h > 0, ‖ψ h‖ = 1)
    {R : ℝ} (hR : 0 < R) {K : ℝ → Finset Site} (hk : ∀ h > 0, K h ⊆ J h)
    {A : ℝ} (hA : 0 ≤ A) (hq : ∀ h > 0, ∀ i ∈ K h, sqLength ((q h).2 i) ≤ A^2 ∧
      sqLength ((p h).2 i) ≤ A^2) :
    Tendsto (fun h => total (B h) h ((R+A)^2) (K h)) (𝓝[>] 0) (𝓝 0) := by
  refine vanishing (ht R hR) (fun _ _ => total_nonneg _ _ _ _) (fun h hh => ?_)
  refine attenuate (B h) (W h) (ψ h) (hu h hh) hh (add_nonneg hR.le hA) (K h)
    0 (orbit_meas _ _ _ _ _ _) ?_
  intro z hz i hi
  rw [Pi.zero_apply,sub_zero]
  exact orbit_block (B h) (W h) hR.le hA hz (hk h hh hi)
    (hq h hh i hi).1 (hq h hh i hi).2

/-- The necessity direction allows h-dependent, unbounded frames. There
is no independence assumption on any of the measured states. -/
theorem Tracks.necessary (ht : Tracks B W ψ J q p) (hu : ∀ h > 0, ‖ψ h‖ = 1)
    (hf : Fading q p) : Criterion B J := by
  obtain ⟨F,hF,hq⟩ := hf.bounded
  have hfull := ht.section hu zero_lt_one (K:=J) (fun _ _ => Finset.Subset.refl _)
    hF.le (fun h hh i _ => hq h hh i)
  intro η hη
  let A := Real.sqrt η / 2
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨D,hd⟩ := hf.tail A hA
  have hhigh := ht.section hu hA (K:=fun h => J h \ D)
    (fun _ _ => Finset.sdiff_subset) hA.le (fun h hh i hi => hd h hh i (Finset.mem_sdiff.mp hi).2)
  rw [show (A + A)^2 = η by unfold A; rw [add_halves,Real.sq_sqrt hη.le]] at hhigh
  have hlow := finite_loss (by positivity : 0 < (1+F)^2) hη hfull D
  have he := hhigh.add hlow
  rw [add_zero] at he
  refine he.congr (fun h => ?_)
  have hs : J h \ (D ∩ J h) = J h \ D := by
    ext i
    simp only [Finset.mem_sdiff,Finset.mem_inter]
    tauto
  dsimp only [total]
  rw [← hs]
  exact Finset.sum_sdiff Finset.inter_subset_right

/-- In clipping-radius units the i-th exponent uses b_i = a exp(-cost i). -/
theorem Criterion.scales (ht : Criterion B J) {a η : ℝ} (ha : 0 < a) (hη : 0 < η) :
    Tendsto (fun h => ∑ i ∈ J h, Real.exp
      (-(η * (a * LatticeAtlas.envelope (idx i 0))^2 / (h * (gain (B h) i)^2))))
        (𝓝[>] 0) (𝓝 0) := by
  have hs := ht (η*a^2) (by positivity)
  simp only [total,leakage,mul_pow,mul_assoc] at hs ⊢
  exact hs

#print axioms Tracks.necessary
#print axioms Criterion.scales

end ADM.Quantum.AntiWick.Infinite.Shell

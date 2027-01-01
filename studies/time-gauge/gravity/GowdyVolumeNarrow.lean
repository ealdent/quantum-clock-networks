import GowdyVolumeNarrowLower

/-! # A common bounded-energy family with arbitrarily high initial speeds

For each prescribed threshold, the preparation scale is chosen once
and held fixed along the refining sequence. The physical operators
are unchanged. A uniform upper bound uses fixed ℏ and positive steps.
The lower bound alone needs neither fixed ℏ nor a positive ψ step. -/
noncomputable section
namespace ADM.Gowdy.VolumeNarrow
open VolumeRotor
open VolumeTrial (product product_support)
open VolumeGraph (fixed spacing spacing_pos spacing_cover diff square square_inner)
open VolumeMoving (physical physicalT physicalV)
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 350000
set_option maxRecDepth 3400
open VolumePhase (μ)
open VolumeForce (radius radius_pos)
open Filter

theorem finite {w u D : ℝ} (hw : 0 < w) (hu : 0 < u) (hD : 0 < D) :
    ∃ R : ℝ, 1 ≤ R ∧ ∃ a : ℝ, 0 < a ∧
      ∀ (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ),
        2 ≤ N → 0 < δ → δ ≤ a → w ≤ (m:ℝ)*δ → u ≤ |hbar| →
        D < μ (physical (lattice N m δ η hbar)) (state N m δ η hbar R) N 0 := by
  refine ⟨target w u D,one_le_target _ _ _,radius w u D,radius_pos hw hu hD,?_⟩
  intro N m _ _ δ η hbar hn hd hs hp hh
  exact lower N m hw hu hD le_rfl hh hn hd hs hp

variable {ι : Type*} {l : Filter ι} {N m : ι → ℕ} {δ b : ι → ℝ}
  [∀ i, NeZero (N i)] [∀ i, NeZero (m i)] (η : ι → ℝ) {D : ℝ}

theorem high {hbar : ι → ℝ} (h : VolumeGraph.Refines l N m δ hbar b) (hD : 0 < D) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ i in l,
      D < μ (physical (lattice (N i) (m i) (δ i) (η i) (hbar i)))
        (state (N i) (m i) (δ i) (η i) (hbar i) R) (N i) 0 := by
  obtain ⟨w,hw,hspan⟩ := h.span
  obtain ⟨u,hu,hq⟩ := h.quantum
  obtain ⟨R,hR,a,ha,he⟩ := finite hw hu hD
  refine ⟨R,hR,?_⟩
  filter_upwards [hspan,hq,h.mesh.eventually_lt_const ha,
    h.sites.eventually (eventually_ge_atTop 2)] with i hi hhi hd hn
  exact he _ _ _ _ _ hn (pos_of_mul_pos_right (hw.trans_le hi) (Nat.cast_nonneg _))
    hd.le hi hhi

theorem band {hbar : ℝ} (h : VolumeGraph.Refines l N m δ (fun _ => hbar) b)
    (hη : ∀ᶠ i in l, 0 < η i) (hD : 0 < D) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ i in l,
      let speed := μ (physical (lattice (N i) (m i) (δ i) (η i) hbar))
        (state (N i) (m i) (δ i) (η i) hbar R) (N i) 0
      D < speed ∧ speed ≤ VolumeTrial.cost (R*hbar) 0 := by
  obtain ⟨R,hR,he⟩ := high η h hD
  obtain ⟨w,hw,hspan⟩ := h.span
  refine ⟨R,hR,?_⟩
  filter_upwards [he,hspan,hη] with i hi hs hηi
  exact ⟨hi,upper _ _ hbar hR (pos_of_mul_pos_right (hw.trans_le hs) (Nat.cast_nonneg _)) hηi⟩

#print axioms finite
#print axioms high
#print axioms band
end ADM.Gowdy.VolumeNarrow

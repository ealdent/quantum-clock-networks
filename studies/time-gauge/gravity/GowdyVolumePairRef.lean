import GowdyVolumePairRefLimit

/-! # A common refining subsequence with a prescribed gap

The operator, scale carrier and grids are identical for the two states.
Only the preparation is changed, by one constant independent of the grid.
-/
noncomputable section
namespace ADM.Gowdy.VolumePairRef
open Filter Set
open VolumeRotor (lattice)
open VolumeGraph (fixed Refines)
open VolumeMoving (physical physicalSplit)
open VolumePhase (μ)
open VolumeMovFloor (rate)
open VolumeTrial (cost)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {N m : ℕ → ℕ} [∀ i, NeZero (N i)] [∀ i, NeZero (m i)]
  {δ η : ℕ → ℝ} {hbar H D R : ℝ} {φ ψ : ℕ → ℕ} {g l u : ℝ → ℝ}
local notation "A" => fun i => lattice (N i) (m i) (δ i) (η i) hbar
local notation "floors" => fun i => rate (N i) (m i) (δ i) (η i) hbar
local notation "trials" => fun i => VolumeTrial.state (N i) (m i) (δ i) (η i) hbar
local notation "tents" => fun r i => VolumeNarrow.state (N i) (m i) (δ i) (η i) hbar r
local notation "slow" => fun i => μ (physical (A i)) (trials i) (N i:ℝ)
local notation "fast" => fun r i => μ (physical (A i)) (tents r i) (N i:ℝ)

theorem of_limits
    (hr : Refines atTop N m δ (fun _ => hbar) (fun _ => 0))
    (hH : 0 < H) (hR : 1 ≤ R) (hφ : StrictMono φ)
    (hg : VolumeMovFloor.Limit hbar (floors ∘ φ) g)
    (hl : VolumeSmooth.Limit (cost hbar 0) (slow ∘ φ) l)
    (hu : VolumeSmooth.Limit (cost (R*hbar) 0) ((fast R) ∘ φ) u)
    (he : ∀ᶠ i in atTop, Real.exp (2*H) * (Real.exp (2*H) * cost hbar 0 + D) <
      fast R i 0) : Limit N m δ η hbar H D R φ g l u := by
  have h := ge_of_tendsto (hu.pointwise 0)
    (hφ.tendsto_atTop.eventually (he.mono fun _ hi => hi.le))
  exact ⟨hR,hg,hl,hu,
    state_slope (η:=η) trials (fun _ => VolumeTrial.state_norm _ _ _ _ _) hr hφ hl,
    state_slope (η:=η) (tents R) (fun _ => VolumeNarrow.state_norm _ _ _ _ _ _) hr hφ hu,
    separate hl.regular hu.regular hH h⟩

theorem extract_all
    (hr : Refines atTop N m δ (fun _ => hbar) (fun _ => 0))
    (hδ : ∀ᶠ i in atTop, 0 < δ i) (hη : ∀ᶠ i in atTop, 0 < η i)
    (hH : 0 < H) (hD : 0 < D) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ ξ : ℕ → ℕ, StrictMono ξ →
      ∃ (τ : ℕ → ℕ) (g l u : ℝ → ℝ), StrictMono τ ∧ Limit N m δ η hbar H D R (ξ ∘ τ) g l u := by
  have ht : 0 < Real.exp (2*H) * (Real.exp (2*H) * cost hbar 0 + D) :=
    mul_pos (Real.exp_pos _) (add_pos (mul_pos (Real.exp_pos _) (VolumeTrial.cost_pos _ _)) hD)
  obtain ⟨R,hR,he⟩ := VolumeNarrow.high η hr ht
  have hl : ∀ᶠ i in atTop, VolumeSmooth.Controlled (cost hbar 0) (slow i) := by
    filter_upwards [hδ,hη] with i hd hh
    exact VolumeSmooth.μ_control (physicalSplit (A i)) _ _ (trial_upper hbar _ _ hd hh)
  have hu : ∀ᶠ i in atTop, VolumeSmooth.Controlled (cost (R*hbar) 0) (fast R i) := by
    filter_upwards [hδ,hη] with i hd hh
    exact VolumeSmooth.μ_control (physicalSplit (A i)) _ _ (VolumeNarrow.upper _ _ hbar hR hd hh)
  refine ⟨R,hR,?_⟩
  intro ξ hξ
  letI : ∀ i, NeZero ((N ∘ ξ) i) := fun i => inferInstanceAs (NeZero (N (ξ i)))
  letI : ∀ i, NeZero ((m ∘ ξ) i) := fun i => inferInstanceAs (NeZero (m (ξ i)))
  obtain ⟨ρ,g,hρ,hg⟩ := VolumeMovFloor.extract_eventually (η := η ∘ ξ)
    (VolumeFloor.refines_comp hr hξ) (hξ.tendsto_atTop.eventually hη)
  let φ := ξ ∘ ρ
  have hφ : StrictMono φ := hξ.comp hρ
  obtain ⟨ψ,l,hψ,hl'⟩ := VolumeSmooth.compact_eventually (G := slow ∘ φ)
    (hφ.tendsto_atTop.eventually hl)
  obtain ⟨χ,u,hχ,hu'⟩ := VolumeSmooth.compact_eventually (G := fast R ∘ (φ ∘ ψ))
    ((hφ.comp hψ).tendsto_atTop.eventually hu)
  have hi := (hφ.comp hψ).comp hχ
  exact ⟨_,g,l,u,(hρ.comp hψ).comp hχ,of_limits hr hH hR hi ((hg.along hψ).along hχ) (hl'.along hχ) hu' he⟩

theorem extract_tail
    (hr : Refines atTop N m δ (fun _ => hbar) (fun _ => 0))
    (hδ : ∀ᶠ i in atTop, 0 < δ i) (hη : ∀ᶠ i in atTop, 0 < η i)
    (hH : 0 < H) (hD : 0 < D) :
    ∃ (R : ℝ) (φ : ℕ → ℕ) (g l u : ℝ → ℝ), StrictMono φ ∧ Limit N m δ η hbar H D R φ g l u := by
  obtain ⟨R,_,hall⟩ := extract_all hr hδ hη hH hD
  obtain ⟨φ,g,l,u,hφ,hp⟩ := hall id strictMono_id
  exact ⟨R,φ,g,l,u,hφ,hp⟩

theorem extract_rotor
    (hr : Refines atTop N m δ (fun _ => hbar) (fun _ => 0))
    (hδ : ∀ i, 0 < δ i) (hη : ∀ i, 0 < η i)
    (hH : 0 < H) (hD : 0 < D) :
    ∃ (R : ℝ) (φ : ℕ → ℕ) (g l u : ℝ → ℝ), StrictMono φ ∧ Limit N m δ η hbar H D R φ g l u :=
  extract_tail hr (Eventually.of_forall hδ) (Eventually.of_forall hη) hH hD

theorem extract_eventually
    (hr : Refines atTop N m δ (fun _ => hbar) (fun _ => 0))
    (hη : ∀ᶠ i in atTop, 0 < η i)
    (hH : 0 < H) (hD : 0 < D) :
    ∃ (R : ℝ) (φ : ℕ → ℕ) (g l u : ℝ → ℝ), StrictMono φ ∧ Limit N m δ η hbar H D R φ g l u := by
  obtain ⟨w,hw,hspan⟩ := hr.span
  exact extract_tail hr (hspan.mono fun _ hi =>
    pos_of_mul_pos_right (hw.trans_le hi) (Nat.cast_nonneg _)) hη hH hD

#print axioms of_limits
#print axioms extract_all
#print axioms extract_tail
#print axioms extract_rotor
#print axioms extract_eventually
end ADM.Gowdy.VolumePairRef

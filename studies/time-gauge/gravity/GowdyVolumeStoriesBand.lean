import GowdyVolumeStoriesStable

/-! # Transferring entanglement estimates to positive momentum bands -/
noncomputable section
namespace ADM.Gowdy.VolumeStories
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set MeasureTheory History VolumeProp VolumeChannel VolumeEntangled
open ArealFourier (tensor tensor_norm fourier)
open VolumeRotor (separation le_separation separation_le lattice)
open VolumeSequence (Matches)
open VolumeStrong (Budget Concentrates)
open VolumeFloor (primitive)
open VolumePhase (μ)
open VolumeGraph (Refines)
open scoped InnerProductSpace ENNReal
open VolumeConcentration (Calibration calibrate travel)
variable {N m : ℕ → ℕ} [∀ i, NeZero (N i)] [∀ i, NeZero (m i)]
  {δ η : ℕ → ℝ} {hbar H D R : ℝ} {φ ψ : ℕ → ℕ} {g l u : ℝ → ℝ}
local notation "A₀" => fun i => lattice (N i) (m i) (δ i) (η i) hbar
local notation "D₀" => fun i => VolumeGraph.fixed (A₀ i)
local notation "V₀" => fun i => VolumeTrial.state (N i) (m i) (δ i) (η i) hbar
local notation "W₀" => fun i => VolumeNarrow.state (N i) (m i) (δ i) (η i) hbar R
local notation "S₀" => fun i => (N i:ℝ)
local notation "P₀" => fun i => VolumeMoving.physical (A₀ i)
local notation "C₀" => fun i => VolumeMovFloor.rotorCut (N i) (m i) (δ i) (η i) hbar
local notation "Q₀" => fun i => VolumeSubtract.Cut.model (C₀ i)
local notation "Ag" => fun i => inferInstanceAs (NormedAddCommGroup (D₀ i))
local notation "Ip" => fun i => inferInstanceAs (InnerProductSpace ℂ (D₀ i))
local notation "Cp" => fun i => inferInstanceAs (CompleteSpace (D₀ i))


open VolumeBandTest (InBand)
open VolumeFlow (slice)
section Narrow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : Model E} {v w : E} {s t r ε : ℝ} {α β : ℂ} {f z : Weyl.H}

theorem approximate (h : TestAll A v w s t α β f (ε/2)) (hf : ‖f‖ = 1)
    (hz : ‖z‖ = 1) (he : ‖z-f‖ < ε/2) : TestAll A v w s t α β z ε := by
  have hv := h.2.1
  rw [start,LinearIsometryEquiv.norm_map,tensor_norm,hf,one_mul] at hv
  have hn : ‖start s v w α β z‖ = 1 := by
    rw [start,LinearIsometryEquiv.norm_map,tensor_norm,hz,one_mul,hv]
  refine ⟨?_,hn,?_⟩
  · rw [start,← ArealFree.W_shift,ArealFourier.W_tensor]
    exact VolumeRotor.tensor_product _ _
  intro d
  refine ⟨(LinearIsometryEquiv.norm_map _ _).trans hn,?_⟩
  have hl := separation_dist (slice d.model t (start s v w α β z))
    (slice d.model t (start s v w α β f))
  rw [← map_sub,LinearIsometryEquiv.norm_map,start,start,← map_sub,LinearIsometryEquiv.norm_map,
    ← ArealFourier.tensor_sub,tensor_norm,hv,mul_one] at hl
  rw [← Real.dist_eq]
  have hu := (h.2.2 d).2
  rw [← Real.dist_eq] at hu
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add (hl.trans_lt he) hu).trans_eq
    (add_halves ε))

omit [CompleteSpace E] in
theorem positive (hb : InBand 0 r f) (hr : r < s) :
    ArealEnergy.Positive (start s v w α β f) := by
  rw [start,← VolumeBandTest.tensor_shift]
  filter_upwards [hb.translate s,ArealFourier.tensor_ae (shift s f) (unitPart (α • v + β • w))]
    with k hk hkv
  intro hn
  rw [hkv,hk (fun h => by linarith [h.1]),zero_smul]

end Narrow

/-- One fixed normalized envelope and one finite bandwidth. Once translated to
the carriers it is strictly positive, with the claimed accuracy for all times
in the window, on every sufficiently large lattice, for all admissible cuts. -/
theorem Stable.band (h : Stable N m δ η hbar H D R) (hN : Tendsto N atTop atTop)
    (hD : 0 < D) {a : ℝ} (ha : 0 < a) {α β : ℂ} (hα : α ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℝ) (f : Weyl.H), 0 < r ∧ ‖f‖ = 1 ∧ VolumeBandTest.InBand 0 r f ∧
      ∀ᶠ i in atTop, r < S₀ i ∧
        ArealEnergy.Positive (start (S₀ i) (V₀ i) (W₀ i) α β f) ∧
        ∀ t : ℝ, a ≤ |t| → |t| ≤ H →
          TestAll (P₀ i) (V₀ i) (W₀ i) (S₀ i) t α β f ε := by
  have hp := packet_unit (mul_pos hD ha).ne'
  obtain ⟨r,hr,f,hf,hb,he⟩ := VolumeBandTest.truncate _ hp (half_pos hε)
  refine ⟨r,f,hr,hf,hb,?_⟩
  filter_upwards [h a ha α β hα _ (half_pos hε),
    (tendsto_natCast_atTop_atTop.comp hN).eventually (eventually_gt_atTop r)] with i hi hri
  exact ⟨hri,positive hb hri,fun t ht ht' => approximate (hi t ht ht') hp hf he⟩

#print axioms approximate
#print axioms positive
#print axioms Stable.band

end ADM.Gowdy.VolumeStories

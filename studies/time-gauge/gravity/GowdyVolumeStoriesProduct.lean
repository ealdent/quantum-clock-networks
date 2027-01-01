import GowdyVolumeStoriesGauge

/-! # One normalized input tests every subtraction prescription -/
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

open VolumeRotor (tensor_product Product)
open VolumeFlow (slice)
open VolumeSubtract (Cut)

def target (α β : ℂ) : ℝ := min ‖α‖ ‖β‖ / Real.sqrt (‖α‖^2 + ‖β‖^2)

section Finite
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def start (s : ℝ) (v w : F) (α β : ℂ) (f : Weyl.H) : Kin F :=
  shift s (tensor f (unitPart (α • v + β • w)))

def TestAll (A : Model F) (v w : F) (s t : ℝ) (α β : ℂ) (f : Weyl.H) (ε : ℝ) : Prop :=
  let x := start s v w α β f
  Product x ∧ ‖x‖ = 1 ∧ ∀ d : Cut A, ‖slice d.model t x‖ = 1 ∧
    |separation (slice d.model t x) - target α β| < ε

end Finite

variable {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
  [∀ i, CompleteSpace (E i)] {A : ∀ i, Model (E i)} {v w : ∀ i, E i}
  {s t d e : ℕ → ℝ}

theorem all_cuts (hv : ∀ n, ‖v n‖ = 1) (hw : ∀ n, ‖w n‖ = 1)
    (hd : Tracks A v s t d) (he : Tracks A w s t e) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ i, r ≤ |d i - e i|) {α β : ℂ} (hα : α ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, TestAll (A i) (v i) (w i) (s i) (t i) α β (packet r 0) ε := by
  have hf := packet_unit hr.ne'
  obtain ⟨hu,hl⟩ := normalized_limit hv hw hd he hf
    (fun i => disjoint (by rw [abs_of_pos hr]; exact (half_lt_self hr).trans_le (hsep i)))
    (β := β) hα
  filter_upwards [hu,Metric.tendsto_nhds.mp hl ε hε] with i hi hk
  dsimp only [TestAll,start]
  have hn : ‖shift (s i) (tensor (packet r 0) (unitPart (α • v i + β • w i)))‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map,tensor_norm,hf,hi,one_mul]
  refine ⟨?_,hn,?_⟩
  · rw [← ArealFree.W_shift,ArealFourier.W_tensor]
    exact tensor_product _ _
  intro c
  refine ⟨(LinearIsometryEquiv.norm_map _ _).trans hn,?_⟩
  rw [cut,slice_separation]
  rwa [Real.dist_eq] at hk

#print axioms all_cuts

end ADM.Gowdy.VolumeStories

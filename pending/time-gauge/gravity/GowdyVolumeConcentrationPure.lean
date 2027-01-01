import GowdyVolumeConcentrationError

/-! # Concentration forces translation for any limiting kernel at separated scales -/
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

/-- There is room for both the field range and field resolution to tend to
infinity. What matters here is separation from the spatial scale. -/
def Separated (N m : ℕ → ℕ) (δ η : ℕ → ℝ) (hbar : ℝ) : Prop :=
  ∃ H : ℕ → ℝ, Tendsto H atTop atTop ∧
    Tendsto (fun n => envelope (m n) (δ n) (η n) hbar (H n) ^ 2 / N n) atTop (𝓝 (0:ℝ))

omit [∀ i, NeZero (N i)] [∀ i, NeZero (m i)] in
theorem Separated.along (hs : Separated N m δ η hbar) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Separated (N ∘ φ) (m ∘ φ) (δ ∘ φ) (η ∘ φ) hbar := by
  obtain ⟨H,hH,he⟩ := hs
  exact ⟨H ∘ φ,hH.comp hφ.tendsto_atTop,he.comp hφ.tendsto_atTop⟩

theorem Separated.pair (hs : Separated N m δ η hbar) (hn : Tendsto N atTop atTop)
    (hδ : ∀ n, 0 < δ n) (hη : ∀ n, 0 < η n) (t p q : ℝ) :
    Tendsto (fun n => ‖sample (N n) (m n) (δ n) (η n) hbar t p q -
      phase ((q-p)*impulse (N n) (m n) (δ n) (η n) hbar t)‖) atTop (𝓝 0) := by
  obtain ⟨H,hH,he⟩ := hs
  let D := ceiling (cost hbar 0) |t|
  have ht : Tendsto (fun n => (N n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hz := he.sqrt
  rw [Real.sqrt_zero] at hz
  have hu := (error_tendsto ht hz t p D).add (error_tendsto ht hz t q D)
  rw [zero_add] at hu
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hu
  filter_upwards [hH.eventually (eventually_ge_atTop |t|),
    ht.eventually (eventually_ge_atTop (-2*p)),ht.eventually (eventually_ge_atTop (-2*q))]
    with n hl hp hq
  exact local_error (N := N n) (m := m n) (hbar := hbar) (hδ n) (hη n) hl
    (p := p) (q := q) (by linarith) (by linarith)

theorem Separated.pure (hs : Separated N m δ η hbar) (hn : Tendsto N atTop atTop)
    (hδ : ∀ n, 0 < δ n) (hη : ∀ n, 0 < η n) {g : Kernel}
    (hg : Converges (fun n => sample (N n) (m n) (δ n) (η n) hbar) g) :
    ∃ d, (∀ t, Tendsto (fun n => impulse (N n) (m n) (δ n) (η n) hbar t)
      atTop (𝓝 (d t))) ∧ Pure g d :=
  unwrap_path hg (fun t => ⟨_,Eventually.of_forall fun n =>
    impulse_abs (N n) (m n) hbar (hδ n) (hη n) t⟩) (hs.pair hn hδ hη)

#print axioms Separated
#print axioms Separated.along
#print axioms Separated.pair
#print axioms Separated.pure

end ADM.Gowdy.VolumeConcentration

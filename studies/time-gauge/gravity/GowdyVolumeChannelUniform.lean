import GowdyVolumeChannelProduct

/-! # Simultaneous control of log areas and all Borel windows -/
noncomputable section
namespace ADM.Gowdy.VolumeChannel
open Filter Set VolumeProp
open History VolumeFlow MeasureTheory
open Weyl (phase W)
open ArealFourier (tensor fourier)
open ArealWindow (law event)
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)]
  [∀ n, InnerProductSpace ℂ (E n)] [∀ n, CompleteSpace (E n)]

/-- A phase estimate along every choice of log areas in a given set. -/
def TracksOn (A : ∀ n, Model (E n)) (v : ∀ n, E n) (s : ℕ → ℝ)
    (d : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t : ℕ → ℝ, (∀ n, t n ∈ I) → Tracks A v s t (d ∘ t)

variable {A : ∀ n, Model (E n)} {v : ∀ n, E n} {s : ℕ → ℝ} {d : ℝ → ℝ} {I : Set ℝ}

private theorem uniform_of_choices {P : ℕ → ℝ → Prop}
    (h : ∀ t : ℕ → ℝ, (∀ n, t n ∈ I) → ∀ᶠ n in atTop, P n (t n)) :
    ∀ᶠ n in atTop, ∀ b ∈ I, P n b := by
  classical
  rcases I.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · simp
  have he (n : ℕ) : ∃ b ∈ I, P n b → ∀ c ∈ I, P n c := by
    by_cases hh : ∀ c ∈ I, P n c
    · exact ⟨a,ha,fun _ => hh⟩
    push Not at hh
    obtain ⟨b,hb,hn⟩ := hh
    exact ⟨b,hb,fun hh => False.elim (hn hh)⟩
  choose t ht hs using he
  exact (h t ht).mono fun n hn => hs n hn

theorem TracksOn.at_time (h : TracksOn A v s d I) {b : ℝ} (hb : b ∈ I) :
    Tracks A v s (fun _ => b) (fun _ => d b) :=
  h (fun _ => b) (fun _ => hb)

theorem TracksOn.packet (h : TracksOn A v s d I) (hv : ∀ n, ‖v n‖ = 1) (f : Weyl.H)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b ∈ I, ‖output (A n) (v n) (s n) b f -
      target (A n) (v n) (s n) b (d b) f‖ < ε :=
  uniform_of_choices fun t ht => ((h t ht).packet hv f).eventually_lt_const hε

theorem TracksOn.uniform_law (h : TracksOn A v s d I) (hv : ∀ n, ‖v n‖ = 1)
    (f : Weyl.H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b ∈ I, ∀ S : Set ℝ, MeasurableSet S →
      |(law (slice (A n) b (shift (s n) (tensor f (v n)))) S).toReal -
        (law (Weyl.fourier f) ((fun q => q+(d b+3/4*b)) ⁻¹' S)).toReal| < ε :=
  uniform_of_choices fun t ht => (h t ht).uniform_law hv f hε

theorem TracksOn.separation (h : TracksOn A v s d I) (hv : ∀ n, ‖v n‖ = 1)
    (f : Weyl.H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b ∈ I,
      VolumeRotor.separation (evolved (A n) (v n) (s n) b f) < ε ∧
      VolumeRotor.separation (slice (A n) b (shift (s n) (tensor f (v n)))) < ε := by
  refine uniform_of_choices fun t ht => ?_
  exact (((h t ht).separation hv f).eventually_lt_const hε).and
    (((h t ht).slice_separation hv f).eventually_lt_const hε)

#print axioms TracksOn
#print axioms TracksOn.at_time
#print axioms TracksOn.packet
#print axioms TracksOn.uniform_law
#print axioms TracksOn.separation

end ADM.Gowdy.VolumeChannel

import TorusBoundarySamples

/-! # A finite-shot bound with one continuum decoder and spatial bias -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Boundary
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open AntiWick.Infinite.Signal (third third_cont inject inject_derivative inject_origin third_of_force)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable {S : Finset Site}

open MeasureTheory
open AntiWick.Infinite (neutral)
open TorusTomography (Probe table decode)
open TorusRead (Data read_mem)

variable {b : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ha : Window u a}
variable {P : Finset (Probe particles)} {δ ε η t : ℝ} {N : ℕ}

def errorSet (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (ha : Window u a)
    (P : Finset (Probe particles)) (δ t η : ℝ) (N : ℕ) : Set (↥P → Data N) :=
  {w | η < |decode (continuum b ρ ha) (rate b c) s (s-a) (s+a) P δ (observed w) - t|}

theorem error_measurable : MeasurableSet (errorSet b ρ ha P δ t η N) :=
  (Set.to_countable _).measurableSet

theorem shots (h : Resolution b ρ ha P δ) (hd : 0 < δ)
    (B : TorusUnitary.Path ↥neutral)
    (hb : ∀ v ∈ Icc (s-a) (s+a), ‖B.H v - (continuum b ρ ha).H v‖ ≤ ε)
    (ht : t ∈ Icc (s-a) (s+a)) (he : 0 < η) (hn : 0 < N) :
    (law (table B (rate b c) s P t) N).real
        (errorSet b ρ ha P δ t ((η + 2*(|rate b c| * ε * |t-s|))/δ) N) ≤
      (P.card : ℝ) / (4 * (N:ℝ) * η^2) := by
  let p := table B (rate b c) s P t
  have hp : ∀ i, p i ∈ Icc (0:ℝ) 1 :=
    fun i => read_mem B (rate b c) s t _ _ i.val.p_unit i.val.x_unit
  letI := law_probability hp N
  have hs := sampling hp hn he
  rw [Fintype.card_coe] at hs
  refine (measureReal_mono ?_).trans hs
  intro w hw
  change η < ‖observed w - p‖
  by_contra! hn'
  rw [errorSet,Set.mem_setOf_eq] at hw
  refine (not_le.mpr hw) ?_
  exact (h.2.2.2 t ht (observed w) B ε hb).trans
    (div_le_div_of_nonneg_right (add_le_add hn' le_rfl) hd.le)

theorem cutoff_shots (h : Resolution b ρ ha P δ) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ S in atTop, ∀ t ∈ Icc (s-a) (s+a), ∀ η > 0, ∀ N : ℕ, 0 < N →
    (law (table (cylinder b ρ ha S) (rate b c) s P t) N).real
        (errorSet b ρ ha P δ t ((η + 2*(|rate b c| * ε * |t-s|))/δ) N) ≤
      (P.card : ℝ) / (4 * (N:ℝ) * η^2) := by
  filter_upwards [energy_limit ha ε he] with S hS t ht η hh N hN
  exact shots h hd _ (fun v _ => (hS b ρ v).le) ht hh hN

#print axioms error_measurable
#print axioms shots
#print axioms cutoff_shots

end ADM.Quantum.TorusAtlas.Clip.Boundary

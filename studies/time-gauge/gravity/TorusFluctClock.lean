import TorusFluctBinary
import TorusBoundarySamples

/-! # Learning the elapsed log scale from repeated vacuum preparations -/
noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral embed law vacuum)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas Coord cutoff weaken)
open TorusAtlas.Clip (Window data data_mem domain compactSet mem_compactSet cutoff_mem rawQ rawP)
open TorusQuantum (Mode)
open Real (exp)
variable {s c a r t h ε : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site} {e : ChartState → ℝ}
open AntiWick.Infinite (vacuum_unit End)
open Noise (linearPrice)
variable {j : Fin 5}

open MeasureTheory
open TorusAtlas.Clip.Boundary (sampling law_probability)
open TorusRead (Data)
local notation "distribution" => TorusAtlas.Clip.Boundary.law

/-- An h-independent decoding rule calibrates even differences of nearby times.
Here the inputs are exact Born probabilities. -/
theorem duration (w : Window u a) (hw : ∀ i, β.width i = 1) (ρ : TorusQuantum.Width)
    (hε : 0 < ε) : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ j : Fin 5, ∀ r t : ℝ, |r| ≤ a → |t| ≤ a →
      |timeFrom (linearPrice c s ρ) (chances β ρ w j h t) -
        timeFrom (linearPrice c s ρ) (chances β ρ w j h r) - (t-r)| ≤ ε * |t-r| := by
  apply eventually_all.mpr
  intro j
  have ha := shear_gain_ne_zero u.branch s ρ
  simp only [timeFrom,chances_read]
  exact (vacuum_shear_approx w β hw ρ j).elapsed_calibration ha ε hε

def missed (g t ε : ℝ) (N : ℕ) : Set (Bool → Data N) :=
  {x | ε ≤ |timeFrom g (TorusAtlas.Clip.Boundary.observed x) - t|}

theorem measurable_missed (g t ε : ℝ) (N : ℕ) :
    MeasurableSet (missed g t ε N) := (Set.to_countable _).measurableSet

/-- N repetitions of each of the two effects, using independent preparations. -/
theorem shots (w : Window u a) (hw : ∀ i, β.width i = 1) (ρ : TorusQuantum.Width)
    (hε : 0 < ε) : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ j : Fin 5, ∀ t, |t| ≤ a → ∀ N : ℕ, 0 < N →
      (distribution (chances β ρ w j h t) N).real (missed (linearPrice c s ρ) t ε N) ≤
        2 / (4 * (N:ℝ) * tolerance (linearPrice c s ρ) a ε ^ 2) := by
  apply eventually_all.mpr
  intro j
  have ha := shear_gain_ne_zero u.branch s ρ
  filter_upwards [(vacuum_shear_approx w β hw ρ j).decoder ha ε hε] with h hd t ht N hN
  have hp := chances_mem β ρ w j h t
  letI := law_probability hp N
  have he := sampling hp hN (tolerance_pos ha a hε)
  rw [Fintype.card_bool,Nat.cast_ofNat] at he
  refine (measureReal_mono ?_).trans he
  intro x hx
  change _ < ‖TorusAtlas.Clip.Boundary.observed x - chances β ρ w j h t‖
  by_contra! hq
  have hc := (center_dist _ _).trans hq
  rw [chances_read] at hc
  exact not_le.mpr (hd t ht _ hc).2.2 hx

#print axioms duration
#print axioms measurable_missed
#print axioms shots

end ADM.Quantum.Osgood.Fluct

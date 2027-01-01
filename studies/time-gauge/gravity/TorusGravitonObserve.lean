import TorusGravitonStrong
import TorusGravitonHistoryReparam

/-! # Joint observation on the same input and an elapsed-scale observable on histories -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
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
variable {s c a r t J m : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site} {e : ChartState → ℝ}
open Fluct (Family)
open AntiWick.Infinite (Space)
variable {k T : ℝ} {i : Site} {R : Family}

open AntiWick.Infinite (End)
open Sample (ev ev_eq ev_real Hilbert)
variable {N : ℕ} {x : Hilbert} {y ε : ℝ}

open AntiWick.Infinite (vacuum_unit)
variable {n l : ℕ} {h C D : ℝ} {ψ : ℝ → Hilbert}

open TorusAtlas.Clip.Boundary (particles)
variable {h₀ : ℝ} {X : ℝ → ℝ → Hilbert}

open Sample (raw resolution resolution_pos)
variable {δ η b : ℝ} {K L : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}

theorem relational_clock (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β) :
    History.Relational β ρ w timeMeter :=
  History.relational (single_clock w ρ hm vacuum_unit)

theorem ev_near (A : End) (ha : ∀ z, ev z A ∈ Icc 0 (‖z‖^2)) (x y : Hilbert) :
    ev x A ≤ 2 * ev y A + 2 * ‖x-y‖^2 := by
  have e : ev x A + ev (y-(x-y)) A = 2 * ev y A + 2 * ev (x-y) A := by
    have et : ev (y+(x-y)) A + ev (y-(x-y)) A = 2 * ev y A + 2 * ev (x-y) A := by
      simp only [ev_eq,map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,
        inner_sub_right,Complex.add_re,Complex.sub_re]
      ring
    rwa [show y+(x-y) = x by abel] at et
  linarith only [e,(ha (y-(x-y))).1,(ha (x-y)).2]

abbrev Result (h : ℝ) := Joint.Outcome (resolution h)

def outcome (h : ℝ) (p : Result h) : ℝ × ℝ :=
  (raw (resolution h) p.1, amplifier (level h) * raw (resolution h) p.2)

def effect (h : ℝ) (S : Finset (Result h)) : End :=
  Joint.event (timeMeter h) (speedMeter h) (resolution h) S

theorem joint_povm (h : ℝ) :
    Sample.IsPOVM (fun i : Fin ((resolution h+1)*(resolution h+1)) =>
      Joint.measurement (timeMeter h) (speedMeter h) (resolution h)
        (finProdFinEquiv.symm i)) :=
  Joint.povm (reader_sa _) (reader_norm _) (phaseMeter_sa _)
    (phaseMeter_norm _) (meters_commute _ _) _

theorem effect_range (h : ℝ) (S : Finset (Result h)) (x : Hilbert) :
    ev x (effect h S) ∈ Icc 0 (‖x‖ ^ 2) :=
  Joint.event_range (reader_sa _) (reader_norm _) (phaseMeter_sa _)
    (phaseMeter_norm _) (meters_commute _ _) _ x S

def jointCost (s c h η : ℝ) : ℝ :=
  (timeNoise s c (level h) + phaseNoise (level h) +
    (1 + (amplifier (level h))^2) / (resolution h:ℝ)) / η^2

theorem jointCost_zero (s c η : ℝ) :
    Tendsto (fun h => jointCost s c h η) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simpa only [zero_add,zero_div] using ((((timeNoise_zero s c).comp level_limit).add
    (phaseNoise_zero.comp level_limit)).add level_resolution).div_const (η^2)

def Reject (s c h t η : ℝ) (S : Finset (Result h)) : Prop :=
  ∀ p, |(outcome h p).1 - Sample.signal t| < η →
    |(outcome h p).2 - phaseSignal s c (level h) t| < η → p ∉ S

theorem finite_joint (w : Window u a) (ρ : TorusQuantum.Width)
    (hx : x ∈ particles) (hu : ‖x‖ = 1) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β → ∀ t : ℝ, |t| ≤ a →
      ∀ η > 0, ∀ S, Reject s c h t η S →
        ev (run β ρ w x h t) (effect h S) ≤ jointCost s c h η := by
  filter_upwards [finite_errors w ρ hx hu] with h hh β hm t ht η hη S hs
  obtain ⟨hy,hz⟩ := hh β hm t ht
  have hu' := (run_norm β ρ w x h t).trans hu
  refine (Joint.decoded_bound (reader_sa (level h)) (reader_norm _)
    (phaseMeter_sa (level h)) (phaseMeter_norm _) (meters_commute _ _)
    (resolution_pos h) hu' hη (y := Sample.signal t) (z := phaseSignal s c (level h) t)
    (C := amplifier (level h)) (S := S) hs).trans ?_
  exact div_le_div_of_nonneg_right (add_le_add (add_le_add hy hz) le_rfl) (sq_nonneg _)

#print axioms relational_clock
#print axioms ev_near
#print axioms joint_povm
#print axioms effect_range
#print axioms jointCost_zero
#print axioms finite_joint

end ADM.Quantum.Osgood.Pair

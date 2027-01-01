import TorusGravitonSurveySeparation
import TorusGravitonSurveySchedule
import TorusGravitonSurveySampling
import TorusGravitonObserve

/-! # A single sequence of finite measurements for a compact search region -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Survey
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral End vacuum vacuum_unit)
open Sample (Hilbert)
open Edge (Parameters angle)
open Real (exp)
variable {s c a x t k h D C ε η : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {n m : ℕ} {i : Site} {y : Hilbert}
open TorusAtlas.Clip.Boundary (particles)
open Sample (ev)
open Edge (travel travel_unit)
variable {K P : Set Parameters} {B : Set Hilbert} {δ : ℝ} {p : Parameters}

/-- The two frequency scales and table use only the prior calibration region.
All unknowns and the desired accuracy come after their choice. -/
structure Apparatus (K : Set Parameters) where
  table : Table K
  index : ℕ → ℕ
  diverges : Tendsto index atTop atTop
  le : ∀ n, index n ≤ n
  tuned : ∀ᶠ n : ℕ in atTop, ∀ p ∈ K, ∀ j : Probe, ∀ i ∈ group n j,
    ‖disk (p.1 * siteFreq i) p.2.1 p.2.2 - signature (scene n p) j.1‖ <
      table.radius (index n) / ((index n:ℝ)+1)
  vanishes : Tendsto (fun n => noise (table.radius (index n)) n (index n)) atTop (𝓝 0)

theorem apparatus_exists (hK : IsCompact K) (hne : K.Nonempty) (hk : ∀ p ∈ K, p.1 ≠ 0) :
    Nonempty (Apparatus K) := by
  obtain ⟨d⟩ := table_exists hK hne hk
  let R (n m : ℕ) := ∀ p ∈ K, ∀ j : Probe, ∀ i ∈ group n j,
    ‖disk (p.1 * siteFreq i) p.2.1 p.2.2 - signature (scene n p) j.1‖ <
      d.radius m / ((m:ℝ)+1)
  have hr (m : ℕ) : ∀ᶠ n in atTop, R n m :=
    sampling hK hk (div_pos (d.pos m) (by positivity))
  obtain ⟨f,hf,hf',hp,hf''⟩ := schedule d.radius d.pos R hr
  exact ⟨⟨d,f,hf,hf',hp,hf''⟩⟩

abbrev Result (n : ℕ) := Record (resolution n)

namespace Apparatus
variable (A : Apparatus K)

/-- Each observation consists of thirteen binomial indices. -/
def estimate (n : ℕ) (o : Result n) : Parameters :=
  (A.table.read (A.index n) (primary o) (secondary (A.index n) o)).1

theorem mem (n : ℕ) (o : Result n) : A.estimate n o ∈ K :=
  (A.table.mem _ _ _).1

def event (n : ℕ) (S : Finset (Result n)) : End :=
  ArrayMeter.event (meter n (A.index n)) (resolution n) S

theorem event_range (n : ℕ) (S : Finset (Result n)) (y : Hilbert) :
    ev y (A.event n S) ∈ Icc 0 (‖y‖^2) :=
  ArrayMeter.event_range (meter_sa n _) (meter_norm n _) (meter_commute n _) _ y S

def cost (n : ℕ) := noise (A.table.radius (A.index n)) n (A.index n)

def Reject (n : ℕ) (p : Parameters) (ε : ℝ) (S : Finset (Result n)) : Prop :=
  ∀ o, dist (code (A.estimate n o)) (code p) < ε → o ∉ S

theorem bound (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ K, ∀ y : Hilbert, ‖y‖ = 1 →
      (∀ j : Probe, ∀ i ∈ group n j, ‖down i n y -
        disk (p.1 * siteFreq i) p.2.1 p.2.2 • y‖ ≤ 1/(n:ℝ)^8) →
      (∀ i ∈ wedge (A.index n), ‖down i (A.index n) y -
        disk (p.1 * siteFreq i) p.2.1 p.2.2 • y‖ ≤ 1/(A.index n:ℝ)^8) →
      ∀ S, A.Reject n p ε S → ev y (A.event n S) ≤ A.cost n := by
  filter_upwards [eventually_gt_atTop 0,A.diverges.eventually (eventually_gt_atTop 0),
    A.tuned,A.diverges.eventually (A.table.accurate ε he)]
    with n hn hm ht hd p hp y hu h₁ h₂ S hs
  let m := A.index n
  let r := scene n p
  let b := A.table.radius m / ((m:ℝ)+1) + 1/(n:ℝ)^8
  have hf (j : Probe) (i : Site) (hi : i ∈ group n j) :
      ‖down i n y - signature r j.1 • y‖ ≤ b := by
    rw [← dist_eq_norm]
    refine (dist_triangle _ (disk (p.1*siteFreq i) p.2.1 p.2.2 • y) _).trans ?_
    rw [dist_eq_norm,dist_eq_norm,← sub_smul,norm_smul,hu,mul_one]
    unfold b
    rw [add_comm]
    exact add_le_add (ht p hp j i hi).le (h₁ j i hi)
  have ha (j : Probe) := probe_bound hn m hu j (hf j)
  exact survey_bound (n:=n) (m:=m) (g:=signature r) hm (resolution_pos n) hu
    (A.table.pos m) (show 0 < 1/Real.sqrt ((m:ℝ)+1) by positivity)
    ha (correction_bound r hm hu h₂) (S:=S) fun o h₁' h₂' =>
      hs o (hd r (scene_mem n hp) (primary o) (secondary m o) h₁' h₂')

#print axioms mem
#print axioms event_range
#print axioms bound

end Apparatus

#print axioms apparatus_exists

end ADM.Quantum.Osgood.Pair.Survey

import TorusGravitonSurveyLoss
import TorusGravitonSurveyStability

/-! # Eliminating the compact calibration prior -/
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
open Edge (elapsed duration)

def tolerance (b : ℕ) : ℝ := 1 / ((b:ℝ)+1)

theorem tolerance_pos (b : ℕ) : 0 < tolerance b := by unfold tolerance; positivity

theorem tolerance_zero : Tendsto tolerance atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Validity can be checked at the level of the ideal readings, independently
of the unknown chart, state or band transport constants. -/
def Valid (b n : ℕ) (A : Apparatus (box b)) : Prop :=
  b ≤ A.index n ∧ ∀ p ∈ box b, ∀ y : Hilbert, Tracks n (A.index n) p y →
    ∀ S : Finset (Result n), (∀ o, penalty (A.estimate n o,p) < tolerance b → o ∉ S) →
      ev y (A.event n S) < tolerance b

theorem eventually_valid (b : ℕ) (A : Apparatus (box b)) :
    ∀ᶠ n : ℕ in atTop, Valid b n A := by
  obtain ⟨η,hη,hr⟩ := report_radius (box_compact b) (box_valid b) (box_compact b)
    Subset.rfl penalty_continuous.continuousOn
    (fun _ _ _ _ he => penalty_zero he) (tolerance_pos b)
  filter_upwards [A.diverges.eventually (eventually_ge_atTop b),A.bound hη,
    A.vanishes.eventually (gt_mem_nhds (tolerance_pos b))] with n hn hb hc
  refine ⟨hn,fun p hp y hy S hs => ?_⟩
  exact (hb p hp y hy.1 hy.2.1 hy.2.2 S
    fun o ho => hs o (hr _ (A.mem n o) p hp ho)).trans_lt hc

/-- One apparatus works on successively larger bounded regions. -/
structure Universal where
  device : ∀ b, Apparatus (box b)
  stage : ℕ → ℕ
  grows : Tendsto stage atTop atTop
  valid : ∀ᶠ n in atTop, Valid (stage n) n (device (stage n))

theorem universal_exists : Nonempty Universal := by
  classical
  let d (b : ℕ) := Classical.choice (apparatus_exists
    (box_compact b) (box_nonempty b) (box_valid b))
  let good (n b : ℕ) := Valid b n (d b)
  let f (n : ℕ) := Nat.findGreatest (good n) n
  refine ⟨⟨d,f,tendsto_atTop.2 fun b => ?_,?_⟩⟩
  · filter_upwards [eventually_ge_atTop b,eventually_valid b (d b)] with n hn he
    exact Nat.le_findGreatest hn he
  · filter_upwards [eventually_valid 0 (d 0)] with n hn
    change good n (f n)
    exact Nat.findGreatest_spec (Nat.zero_le n) (show good n 0 from hn)

namespace Universal
variable (U : Universal)

def index (n : ℕ) : ℕ := (U.device (U.stage n)).index n

theorem index_limit : Tendsto U.index atTop atTop :=
  tendsto_atTop_mono' _ (U.valid.mono (fun _ h => h.1)) U.grows

theorem le (n : ℕ) : U.index n ≤ n := (U.device _).le n

def estimate (n : ℕ) (o : Result n) : Parameters := (U.device (U.stage n)).estimate n o

def event (n : ℕ) (S : Finset (Result n)) : End := (U.device (U.stage n)).event n S

theorem event_range (n : ℕ) (S : Finset (Result n)) (y : Hilbert) :
    ev y (U.event n S) ∈ Icc 0 (‖y‖^2) := (U.device _).event_range n S y

theorem estimate_valid (n : ℕ) (o : Result n) : (U.estimate n o).1 ≠ 0 :=
  box_valid _ _ ((U.device _).mem n o)

theorem bound (a : ℝ) (hk : k ≠ 0) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ x t : ℝ, |x| ≤ a → |t| ≤ a →
      ∀ y : Hilbert, Tracks n (U.index n) (k,x,t) y →
      ∀ S : Finset (Result n), (∀ o, penalty (U.estimate n o,(k,x,t)) < ε → o ∉ S) →
        ev y (U.event n S) < δ := by
  filter_upwards [U.grows.eventually (covers (a:=a) hk),U.valid,
    U.grows.eventually (tolerance_zero.eventually (gt_mem_nhds he)),
    U.grows.eventually (tolerance_zero.eventually (gt_mem_nhds hd))]
    with n hn hv hε hδ x t hx ht y hy S hs
  exact (hv.2 _ (hn x t hx ht) y hy S fun o ho => hs o (ho.trans hε)).trans hδ

def protocol : Protocol Set.univ where
  index := U.index
  diverges := U.index_limit
  le := U.le
  event := U.event
  event_range := U.event_range
  Reject n p ε S := ∀ o, penalty (U.estimate n o,p) < ε → o ∉ S
  bound := by
    intro a k hk ε δ he hd
    filter_upwards [U.bound a hk he hd] with n hb x t hx ht _
    exact hb x t hx ht

#print axioms index_limit
#print axioms le
#print axioms event_range
#print axioms estimate_valid
#print axioms bound

end Universal
#print axioms tolerance_pos
#print axioms tolerance_zero
#print axioms eventually_valid
#print axioms universal_exists

end ADM.Quantum.Osgood.Pair.Survey

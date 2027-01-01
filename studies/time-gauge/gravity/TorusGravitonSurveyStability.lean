import TorusGravitonSurveyApparatus
import TorusGravitonLevel

/-! # Lifting detector bounds to compact sets of unknown input states -/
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

theorem budgetBelow (hh : 0 < h) (hh' : h ≤ 1) (hle : m ≤ level h) : Budget h m :=
  (level_price_uniform hh hh' hle).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle)

theorem travel_diff (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (h x t : ℝ) (y z : Hilbert) :
    ‖travel β ρ w h x y t - travel β ρ w h x z t‖ = ‖y-z‖ := by
  rw [travel,travel,← map_sub,LinearIsometryEquiv.norm_map,← map_sub,LinearIsometryEquiv.norm_map]

/-- These are consequences of the evolution, stated as a condition on the vector
at the final epoch alone. -/
def Tracks (n m : ℕ) (p : Parameters) (y : Hilbert) : Prop :=
  ‖y‖ = 1 ∧
  (∀ j : Probe, ∀ i ∈ group n j, ‖down i n y -
    disk (p.1 * siteFreq i) p.2.1 p.2.2 • y‖ ≤ 1/(n:ℝ)^8) ∧
  (∀ i ∈ wedge m, ‖down i m y -
    disk (p.1 * siteFreq i) p.2.1 p.2.2 • y‖ ≤ 1/(m:ℝ)^8)

/-- A measured event whose probability is small on every vector satisfying
the two band residual estimates. -/
structure Protocol (K : Set Parameters) where
  index : ℕ → ℕ
  diverges : Tendsto index atTop atTop
  le : ∀ n, index n ≤ n
  event : ∀ n, Finset (Result n) → End
  event_range : ∀ n S y, ev y (event n S) ∈ Icc 0 (‖y‖^2)
  Reject : ∀ n, Parameters → ℝ → Finset (Result n) → Prop
  bound : ∀ a k : ℝ, k ≠ 0 → ∀ ε δ : ℝ, 0 < ε → 0 < δ →
    ∀ᶠ n : ℕ in atTop, ∀ x t : ℝ, |x| ≤ a → |t| ≤ a → (k,x,t) ∈ K →
      ∀ y : Hilbert, Tracks n (index n) (k,x,t) y →
        ∀ S, Reject n (k,x,t) ε S → ev y (event n S) < δ

namespace Protocol
variable (A : Protocol K)

def Accurate (w : Window u a) (ρ : TorusQuantum.Width) (h ε δ : ℝ) (y : Hilbert) : Prop :=
  ∀ β : ScaleTT.Frame, Matched s β →
    ∀ x t : ℝ, |x| ≤ a → |t| ≤ a → (scale s c,x,t) ∈ K →
    ∀ S, A.Reject (level h) (scale s c,x,t) ε S →
      ev (travel β ρ w h x y t) (A.event (level h) S) < δ

theorem finite (w : Window u a) (ρ : TorusQuantum.Width)
    (hy : y ∈ particles) (hu : ‖y‖ = 1) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, A.Accurate w ρ h ε δ y := by
  obtain ⟨D,_,hD⟩ := finite_quiet hy hu
  have hr := rapid_from w ρ hy hu hD 8
  have hmain : Tendsto (fun n : ℕ => (n:ℝ)^4) atTop atTop :=
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have haux : Tendsto (fun n : ℕ => (A.index n:ℝ)^5) atTop atTop :=
    (tendsto_pow_atTop (by decide : 5 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.comp A.diverges)
  filter_upwards [Ioc_mem_nhdsGT (pow_pos (inv_pos.mpr (allowance_positive s)) 2),
    Ioc_mem_nhdsGT (show (0:ℝ)<1 by norm_num),
    level_limit.eventually (A.bound a _ (scale_ne s u.branch) ε δ he hd),
    level_limit.eventually hr,level_limit.eventually (A.diverges.eventually hr),
    level_limit.eventually group_freq,
    level_limit.eventually (hmain.eventually (eventually_gt_atTop D)),
    level_limit.eventually (haux.eventually (eventually_gt_atTop D))]
    with h hs h₁ hb hr₁ hr₂ hg hn hm β hβ x t hx ht hp S hS
  refine hb x t hx ht hp _ ⟨travel_unit β ρ w h x t hu,?_,?_⟩ S hS
  · intro j i hi
    exact hr₁ h hs.1 hs.2 (budgetBelow hs.1 h₁.2 le_rfl) β hβ i
      (hn.trans_le (hg j i hi).1) (hg j i hi).2 x t hx ht
  · intro i hi
    exact hr₂ h hs.1 hs.2 (budgetBelow hs.1 h₁.2 (A.le _)) β hβ i
      (hm.trans_le (wedge_freq hi).1) (wedge_freq hi).2 x t hx ht

theorem near {z : Hilbert} (hz : A.Accurate w ρ h ε (δ/4) z)
    (hn : ‖y-z‖ < Real.sqrt (δ/4)) : A.Accurate w ρ h ε δ y := by
  intro β hβ x t hx ht hp S hS
  have hb := ev_near _ (A.event_range (level h) S)
    (travel β ρ w h x y t) (travel β ρ w h x z t)
  rw [travel_diff] at hb
  have hb' := (Real.lt_sqrt (norm_nonneg _)).mp hn
  linarith only [hb,hb',hz β hβ x t hx ht hp S hS]

theorem accurate (w : Window u a) (ρ : TorusQuantum.Width)
    (hu : ‖y‖ = 1) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, A.Accurate w ρ h ε δ y := by
  obtain ⟨z,hz,hzu,hn⟩ := nearby hu (show 0 < Real.sqrt (δ/4) by positivity)
  filter_upwards [A.finite w ρ hz hzu he (show 0 < δ/4 by positivity)] with h hh
  exact A.near hh hn

theorem uniform (w : Window u a) (ρ : TorusQuantum.Width)
    (hB : IsCompact B) (hu : ∀ y ∈ B, ‖y‖ = 1) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ y ∈ B, A.Accurate w ρ h ε δ y := by
  obtain ⟨R,hsub,hR,hcov⟩ := hB.finite_cover_balls (show 0 < Real.sqrt (δ/4) by positivity)
  have hy := (eventually_all_finite hR).mpr (fun y hy =>
    A.accurate w ρ (hu y (hsub hy)) he (show 0 < δ/4 by positivity))
  filter_upwards [hy] with h hh y hy'
  obtain ⟨z,hzr,hn⟩ := mem_iUnion₂.mp (hcov hy')
  rw [Metric.mem_ball,dist_eq_norm] at hn
  exact A.near (hh z hzr) hn

#print axioms finite
#print axioms near
#print axioms accurate
#print axioms uniform

end Protocol
#print axioms budgetBelow
#print axioms travel_diff

end ADM.Quantum.Osgood.Pair.Survey

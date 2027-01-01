import TorusCanonicalSurfacePrecision

/-! # The actual coherent-order fringe with errors in both tables and the launch -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice (kick kick_unitary kick_norm)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index creator creator_sum creator_zero pulse
  pulse_norm inverseAt wave flipIndex probeFactor arm chance)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1500000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C : ℝ}

open Pair.Sample (ev)
variable {P : Apparatus ρ w D} {h : ℝ} {n : ℕ} {b : Trial} {N : ℝ → ℕ}

/-- Laboratory probability of outcome 1. Neither the payload x nor the ideal
target appears in this expression. The unknown reading enters via clockU alone. -/
def run (P : Apparatus ρ w D) (h : ℝ) (n : ℕ) (A B : Table P h)
    (r v : ℝ) (β : ScaleTT.Frame) (t : Reading a) (y : ↥neutral) : ℝ :=
  ev (clockU (atPlanck β h) ρ w t.val y) (tablePOVM P h n A B r v 1)

theorem Trial.fringe (b : Trial) {x : Fock.Space} (hx : ‖x‖ = 1) (r : ℝ) :
    ‖b.phase r - Complex.I‖^2/4 = ADM.Slice.GraphFlux.chance b.admissible x b.index b.test.T b.test.F r := by
  rw [ADM.Slice.GraphFlux.chance_eq b.test.space b.admissible hx]
  unfold Trial.phase
  have hg := ADM.Slice.GraphFlux.fringe
    (-2*r*TorusSpace.avg (ADM.Slice.GraphFlux.dot b.test.F
      (ADM.Slice.GraphFlux.wave b.test.T b.index))) true
  rw [show arm true = Complex.I from rfl] at hg
  rw [hg,neg_mul,neg_mul,Real.sin_neg]
  simp only [↓reduceIte]
  ring

/-- A quantitative estimate for fixed cuts, before the small-h limit. -/
theorem run_bound (hh : 0 < h) {β : ScaleTT.Frame} {t : Reading a}
    {x : Fock.Space} {y : ↥neutral} {r : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {A B : Table P h}
    (ha : ∀ k, ‖A k - load P h b.detector k‖ ≤ precision P h n)
    (hb : ∀ k, ‖B k - load P h b.standard k‖ ≤ precision P h n)
    (hq : Causal.Report (fire P b.detector n h r).val (fire P b.standard n h b.strength).val
      (b.phase r) (P.launched h β t x) ε) :
    |run P h n A B r b.strength β t y - ADM.Slice.GraphFlux.chance b.admissible x b.index b.test.T b.test.F r| <
      ε + 2*(h*|r| + h*|b.strength| + ‖y - P.initial h x‖) := by
  let U := clockU (atPlanck β h) ρ w t.val
  have hu : ‖U y‖ = 1 := (U.norm_map _).trans hy
  have hd : ‖U y - P.launched h β t x‖ = ‖y - P.initial h x‖ := by
    change ‖U y - U (P.initial h x)‖ = _
    rw [← map_sub,U.norm_map]
  have hd' := (report_stable hq (table_unitary P h n A r)
    (table_unitary P h n B b.strength) hu (precise_kick P h n hh ha r)
      (precise_kick P h n hh hb b.strength)).interference hu Complex.norm_I
  rw [hd,b.fringe hx] at hd'
  exact hd'

/-- A table remains usable simultaneously for all matched frames, common
readings, bounded strengths, and normalized inputs in the compact set. -/
theorem Calibrated.robust (hc : Calibrated P N b)
    (C : ℝ) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ A B : Table P h,
      (∀ k, ‖A k - load P h b.detector k‖ ≤ precision P h (N h)) →
      (∀ k, ‖B k - load P h b.standard k‖ ≤ precision P h (N h)) →
      ∀ x ∈ K, ‖x‖ = 1 → ∀ y : ↥neutral, ‖y‖ = 1 → ‖y-P.initial h x‖ ≤ h →
      ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ t : Reading a, ∀ r : ℝ, |r| ≤ C →
      |run P h (N h) A B r b.strength β t y -
        ADM.Slice.GraphFlux.chance b.admissible x b.index b.test.T b.test.F r| < ε := by
  let L := |C|+|b.strength|+1
  have hl : 0 < 4*L := by unfold L; positivity
  filter_upwards [self_mem_nhdsWithin, hc.report C hK (half_pos he),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos he hl))]
    with h hh hs hδ A B ha hb x hx hu y hy hd β hm t r hr
  have hh' : 0 < h := hh
  have hg := (lt_div_iff₀ hl).mp (show h < ε/(4*L) from hδ)
  refine (run_bound hh' hu hy ha hb (hs β hm t x hx r hr)).trans ?_
  unfold L at hg
  linarith only [hg,hd,mul_le_mul_of_nonneg_left (hr.trans (le_abs_self _)) hh'.le]

#print axioms run_bound
#print axioms Calibrated.robust
end ADM.Quantum.Osgood.Quadratic.Canonical.Surface

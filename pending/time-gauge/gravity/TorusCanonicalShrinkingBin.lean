import TorusCanonicalShrinkingUniform

/-! # Jointly varying quantum parameter and displayed interval -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Quotient
open Filter Set MeasureTheory
open scoped Classical Topology InnerProductSpace ENNReal Real
open ADM.Gowdy.History (Dynamics Kin tests)
open AntiWick.Infinite (End neutral)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum)
open Pair.Sample (IsPOVM ev)
open Pair.History (Experiment result valid_result record regular_flow uniform_prob
  uniform_window Concentrates BinLaw miss averaged observable_inner mismatch mismatch_meas uniform)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {s c a h ε C D N r l x : ℝ} {u : Atlas s c} (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
  (w : Window u a) {n : ℝ → ℕ}

variable {v : ℝ → ↥neutral} {E : (h : ℝ) → Fin (n h) → End}
  {d : (h : ℝ) → Fin (n h) → ℝ} {μ : Measure ℝ}
  {keep : (h : ℝ) → Fin (n h) → Prop} {g : ℝ → ℝ} {B : Set ℝ}


/-- A finite bound with separate tracking and signal variation terms. The
reference point may be at either side of the interval. -/
theorem flag_modulus {A ω : ℝ} (he : IsPOVM (E h)) (hv : ‖v h‖ = 1)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hN : 0 < N) (ht : TailAt β ρ w v E d h N C D)
    (hl : -a ≤ l) (hr : r ≤ a) (hlr : l < r) (hw : boundaryCost a N C D ≤ (r-l)/4)
    (hA : 0 ≤ A) (hω : 0 ≤ ω) (hy : |g x| ≤ 1)
    (hk : ∀ t : Reading a, |ev (clockU (atPlanck β h) ρ w t.val (v h))
        (∑ i ∈ Finset.univ.filter (keep h), E h i) - g t.val| ≤ A)
    (hg : ∀ z ∈ Icc l r, |g z - g x| ≤ ω) :
    0 < selected β ρ w v E (Pair.History.uniform a) h (outputs d (Icc l r) h) ∧
    |flag_given β ρ w v E d keep (Pair.History.uniform a) (Icc l r) h - g x| ≤
      2*(A+ω) + 8*boundaryCost a N C D/(r-l) :=
  flag_bound β ρ w he hv hC hD hN ht hl hr hlr hw (add_nonneg hA hω) hy
    (fun t hat => (abs_sub_le _ (g t.val) _).trans (add_le_add (hk t) (hg _ hat)))

variable {N l r : ℝ → ℝ}

/-- Even when the bin probability vanishes, its ratio to the scale volume
converges to one. This also holds for one-sided bins and bins without a fixed center. -/
theorem mass_relative (he : ∀ h > 0, IsPOVM (E h)) (hv : ∀ h > 0, ‖v h‖ = 1)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ht : ∀ᶠ h : ℝ in 𝓝[>] 0, TailAt β ρ w v E d h (N h) C D)
    (hN : Tendsto N (𝓝[>] (0:ℝ)) atTop)
    (hn : Tendsto (fun h => Real.sqrt (N h) * (r h-l h)) (𝓝[>] (0:ℝ)) atTop)
    (hi : ∀ᶠ h : ℝ in 𝓝[>] 0, -a ≤ l h ∧ r h ≤ a) :
    Tendsto (fun h => selected β ρ w v E (Pair.History.uniform a) h
      (outputs d (Icc (l h) (r h)) h) / ((r h-l h)/(2*a))) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have cost := relative_cost a C D hN (width:=fun h => r h-l h) hn
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [self_mem_nhdsWithin,hi,ht,hN.eventually (eventually_gt_atTop 0),
    hn.eventually (eventually_gt_atTop 0),cost.eventually_lt_const (half_pos hε)]
    with h hh hin htail hpos hwpos hcost
  have ha := w.pos
  have hdiff : 0 < r h - l h := pos_of_mul_pos_right hwpos (Real.sqrt_nonneg _)
  have hm := mass_bound β ρ w (he h hh) (hv h hh) hC hD hpos htail hin.1 hin.2
    (sub_pos.mp hdiff).le
  have hw : 0 < (r h - l h)/(2*a) := by positivity
  rw [Real.dist_eq,div_sub' hw.ne',mul_one,abs_div,abs_of_pos hw]
  refine (div_le_div_of_nonneg_right hm hw.le).trans_lt ?_
  rw [show boundaryCost a (N h) C D / a / ((r h - l h)/(2*a)) =
      2*(boundaryCost a (N h) C D / (r h - l h)) by field_simp]
  linarith

/-- Any sequence of shrinking bins containing a specified point, including at
the endpoints. The uniform theorem also permits the reference point to vary. -/
theorem flag_moving (he : ∀ h > 0, IsPOVM (E h)) (hv : ∀ h > 0, ‖v h‖ = 1)
    (hk : TracksFlag β ρ w v E keep g) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ht : ∀ᶠ h : ℝ in 𝓝[>] 0, TailAt β ρ w v E d h (N h) C D)
    (hN : Tendsto N (𝓝[>] (0:ℝ)) atTop)
    (hw : Tendsto (fun h => r h-l h) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hn : Tendsto (fun h => Real.sqrt (N h) * (r h-l h)) (𝓝[>] (0:ℝ)) atTop)
    (hi : ∀ᶠ h : ℝ in 𝓝[>] 0, -a ≤ l h ∧ r h ≤ a ∧ x ∈ Icc (l h) (r h)) :
    (∀ᶠ h : ℝ in 𝓝[>] 0, 0 < selected β ρ w v E (Pair.History.uniform a) h
      (outputs d (Icc (l h) (r h)) h)) ∧
    Tendsto (fun h => flag_given β ρ w v E d keep (Pair.History.uniform a)
      (Icc (l h) (r h)) h) (𝓝[>] (0:ℝ)) (𝓝 (g x)) := by
  have H := flag_resolution β ρ w he hv hk hC hD ht hN hw hn
  constructor
  · filter_upwards [hi,H 1 zero_lt_one] with h hh hres
    exact (hres _ _ _ hh.1 hh.2.1 rfl hh.2.2).1
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hi,H ε hε] with h hh hres
  rw [Real.dist_eq]
  exact (hres _ _ _ hh.1 hh.2.1 rfl hh.2.2).2

#print axioms flag_modulus
#print axioms mass_relative
#print axioms flag_moving

end ADM.Quantum.Osgood.Quadratic.Canonical.Quotient

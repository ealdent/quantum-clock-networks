import SliceRodCalibrate

/-! # Compact families of prepared launches and uniform joint error -/
noncomputable section
namespace ADM.Slice.Rod.StripeClock

open Quantum TorusSpace Filter Set
open scoped Topology Real ContDiff
open TorusAtlas (Atlas Gauge Ball weaken)
open TorusAtlas.Clip (Labels Window)
open NeutralPoint (Equivariant orbit_eval)
open AntiWick.Infinite (neutral AllMode)
open AntiWick.Infinite.Packet (Initialized Localized)
open Osgood (Detector Propagates packetState UniformZero)
open Osgood.Pair
open Motion.Moving (gain gain_pos gain_cap Segment Corresponds Speed LocalBounds)
open Real (exp)
open TorusAtlas

set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1100000
set_option maxRecDepth 4700

variable {s c a T ε H p : ℝ} {u : Atlas s c}
    {d : TorusAtlas.State} {γ : ℝ → TorusAtlas.State} {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}
variable {us : Atlas s (-4*H)}

namespace Joint
open AntiWick.Infinite.Packet (tolerance tolerance_pos tolerance_zero choose_level Controls)
variable {η δ : ℝ} (g : Mesh.Grid 1 δ) (A B : Detector) (D : ℝ × ℝ → ℝ × ℝ)

/-- A small error in the launch represented by the preparation can be
absorbed by tightening the decision threshold. -/
theorem change_launch {η' b b' : ℝ} (hd : η' + dist b b' ≤ η)
    (t h : ℝ) (x : ↥neutral) :
    risk g A B D (|b|,t) η h x ≤ risk g A B D (|b'|,t) η' h x := by
  apply Finset.sum_le_sum_of_subset_of_nonneg _
    (fun i _ _ => (povm g A B h).positive i x)
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  have he := (Finset.mem_filter.mp hi).2
  have hl : dist (|b|,t) (|b'|,t) ≤ dist b b' := by
    simpa [absFirst,Prod.dist_eq] using absFirst_le (b,t) (b',t)
  have ht := dist_triangle_right (report g D i) (|b|,t) (|b'|,t)
  linarith only [ht,he,hl,hd]

theorem finite_net {J : Type} [MetricSpace J] [CompactSpace J] {r : ℝ} (hr : 0 < r) :
    ∃ I : Finset J, ∀ b : J, ∃ c ∈ I, dist b c < r := by
  obtain ⟨I,_,hf,hsub⟩ := (isCompact_univ (X:=J)).finite_cover_balls hr
  refine ⟨hf.toFinset,?_⟩
  intro b
  obtain ⟨c,hc,hd⟩ := mem_iUnion₂.mp (hsub (mem_univ b))
  exact ⟨c,hf.mem_toFinset.mpr hc,hd⟩

variable {w : Window u a} {J : Set ℝ} {α : J → Labels}

def riskAt (A B : Detector) (D : ℝ × ℝ → ℝ × ℝ) (β : ScaleTT.Frame)
    (ρ : TorusQuantum.Width) (w : Window u a) (ψ : ℝ → ↥neutral) (b η h t : ℝ) :=
  risk (grid h) A B D (|b|,t) η h (packetState β ρ w ψ h t)

/-- Given pointwise calibrated preparations, produce a single schedule of
finite preparation menus with uniform risk on the whole parameter set. -/
theorem uniformize (hj : IsCompact J) (hc : Continuous α)
    (ψ : J → ℝ → ↥neutral) (hp : ∀ b : J, Initialized (α b) (ψ b))
    (hr : ∀ b : J, ∀ η > 0, UniformZero (𝓝[>] 0) T (riskAt A B D β ρ w (ψ b) b η)) :
    ∃ Ψ : J → ℝ → ↥neutral,
      (∀ b : J, Initialized (α b) (Ψ b)) ∧
      (∀ h, (range (fun b => Ψ b h)).Finite) ∧
      ∀ η > 0, ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ b : J, ∀ t, |t| ≤ T →
        riskAt A B D β ρ w (Ψ b) b η h t < ε := by
  letI : CompactSpace J := isCompact_iff_compactSpace.mp hj
  letI := TopologicalSpace.metrizableSpaceMetric Labels
  choose I hI using fun n => finite_net (J:=J) (tolerance_pos n)
  choose pick hpick hclose using fun n b => hI n b
  let P (h : ℝ) (n : ℕ) := ∀ c ∈ I n,
    Controls (Metric.ball (α c) (tolerance n)) h (tolerance n) (ψ c h) ∧
    ∀ t, |t| ≤ T → |riskAt A B D β ρ w (ψ c) c (tolerance n) h t| < tolerance n
  have hP (n : ℕ) : ∀ᶠ h in 𝓝[>] (0:ℝ), P h n := by
    apply (eventually_all_finset (I n)).mpr
    exact fun c _ => ((hp c).control _ (Metric.ball_mem_nhds _ (tolerance_pos n))
      _ (tolerance_pos n)).and (hr c _ (tolerance_pos n) _ (tolerance_pos n))
  obtain ⟨N,hN,hP'⟩ := choose_level P hP
  have he := tolerance_zero.comp hN
  let Ψ := fun (b : J) (h : ℝ) => ψ (pick (N h) b) h
  refine ⟨Ψ,?_,?_,?_⟩
  · intro b
    refine ⟨fun h hh => (hp _).prepared _ hh,?_⟩
    intro U hu η hη
    obtain ⟨r,hr',hs⟩ := Metric.mem_nhds_iff.mp hu
    have hlim : Tendsto (fun h => pick (N h) b) (𝓝[>] 0) (𝓝 b) := by
      refine Metric.tendsto_nhds.mpr fun r hr => ?_
      filter_upwards [he.eventually (gt_mem_nhds hr)] with h hlt
      exact lt_trans (by rw [dist_comm]; exact hclose (N h) b) hlt
    have hlim' := (hc.tendsto b).comp hlim
    filter_upwards [hP',he.eventually (gt_mem_nhds hη),
      he.eventually (gt_mem_nhds (half_pos hr')),
      hlim'.eventually (Metric.ball_mem_nhds _ (half_pos hr'))] with h hctrl h₁ h₂ h₃
    refine (hctrl _ (hpick (N h) b)).1.mono ((Metric.ball_subset_ball' ?_).trans hs)
      (le_of_lt h₁)
    have ht : tolerance (N h) < r/2 := h₂
    have hu : dist (α (pick (N h) b)) (α b) < r/2 := h₃
    linarith
  · intro h
    apply (((I (N h)).finite_toSet).image (fun c => ψ c h)).subset
    rintro _ ⟨b,rfl⟩
    exact ⟨_, hpick _ b,rfl⟩
  · intro η hη ε hε
    filter_upwards [hP',he.eventually (gt_mem_nhds (half_pos hη)),
      he.eventually (gt_mem_nhds hε)] with h hctrl h₁ h₂ b t ht
    have hd : tolerance (N h) + dist b.val (pick (N h) b).val ≤ η := by
      have h₃ : dist b.val (pick (N h) b).val < tolerance (N h) := hclose _ _
      have h₄ : tolerance (N h) < η/2 := h₁
      linarith
    exact (change_launch (grid h) A B D hd t h _).trans_lt
      ((le_abs_self _).trans_lt (((hctrl _ (hpick (N h) b)).2 t ht).trans h₂))

#print axioms change_launch
#print axioms uniformize
end Joint
end ADM.Slice.Rod.StripeClock

import GowdyVolumeEscapeScale

/-! # Families of clocks on varying Hilbert spaces -/
noncomputable section
namespace ADM.Gowdy.VolumeEscape
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCrossing
open scoped InnerProductSpace ENNReal
variable {ι : Type*} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  {u : Filter ι} {A : ∀ i, Model (E i)} {X : ∀ i, Kin (E i)}
  {s : ι → ℝ} {a b l r ε D : ℝ}

def ScaleTight (u : Filter ι) (X : ∀ i, Kin (E i)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ᶠ i in u, ‖X i - cut R (X i)‖ < ε

def Subcritical (u : Filter ι) (s : ι → ℝ) (X : ∀ i, Kin (E i)) : Prop :=
  ∀ d : ℝ, 0 < d → Tendsto (fun i => ‖X i - cut (d*s i) (X i)‖) u (𝓝 0)

def Grows (u : Filter ι) (s : ι → ℝ) (A : ∀ i, Model (E i)) : Prop :=
  ∀ a b : ℝ, a < b → ∃ D : ℝ, 0 < D ∧ ∀ᶠ i in u, Floor (A i) a b ((s i)^2*D)

def LowerTight (u : Filter ι) (A : ∀ i, Model (E i)) (X : ∀ i, Kin (E i)) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ l : ℝ, ∀ᶠ i in u, below (A i) (X i) a l < ε

def UpperTight (u : Filter ι) (A : ∀ i, Model (E i)) (X : ∀ i, Kin (E i)) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, ∀ᶠ i in u, ‖right r (slice (A i) a (X i))‖^2 < ε

def Localized (u : Filter ι) (A : ∀ i, Model (E i)) (X : ∀ i, Kin (E i)) (a : ℝ) : Prop :=
  LowerTight u A X a ∧ UpperTight u A X a

omit [∀ i, CompleteSpace (E i)] in
theorem ScaleTight.subcritical (hk : ScaleTight u X) (hs : Tendsto s u atTop) :
    Subcritical u s X := by
  intro d hd
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R, _, hR⟩ := hk ε hε
  filter_upwards [hR,(hs.const_mul_atTop hd).eventually (eventually_ge_atTop R)] with i hi ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  exact lt_of_le_of_lt (tail_antitone (X i) ht) hi

theorem tail_forced (hg : Grows u s A) (hs : Tendsto s u atTop) (hab : a < b)
    (hlr : l ≤ r) (hε : 0 < ε) (hx : ∀ᶠ i in u, ‖X i‖ ≤ 1)
    (hp : ∀ᶠ i in u, ε ≤ below (A i) (X i) b r - below (A i) (X i) a l) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ i in u, ε/8 ≤ ‖X i - cut (d*s i) (X i)‖ := by
  obtain ⟨D,hD,hc⟩ := hg a b hab
  obtain ⟨d,hd,hh⟩ := small_fraction (half_pos hε) a b l r D
  refine ⟨d,hd,?_⟩
  filter_upwards [hx,hp,hc,hs.eventually (eventually_gt_atTop 0)] with i hi ht hc' hs'
  linarith only [scaled_tail (A i) hab hlr hD hs' hc' hd.le hi,ht,hh]

theorem negligible (hg : Grows u s A) (hs : Tendsto s u atTop) (hab : a < b)
    (hk : Subcritical u s X) (hx : ∀ᶠ i in u, ‖X i‖ ≤ 1) (l r : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in u, below (A i) (X i) b r - below (A i) (X i) a l < ε := by
  rcases le_total l r with h | h
  · obtain ⟨D,hD,hc⟩ := hg a b hab
    obtain ⟨d,hd,hh⟩ := small_fraction (half_pos hε) a b l r D
    filter_upwards [hx,(hk d hd).eventually_lt_const (show 0 < ε/8 by positivity),
      hc,hs.eventually (eventually_gt_atTop 0)] with i hi ht hc' hs'
    linarith only [scaled_tail (A i) hab h hD hs' hc' hd.le hi,ht,hh]
  · exact Eventually.of_forall fun i =>
      lt_of_le_of_lt (sub_nonpos.mpr (slice_cone (A i) hab.le (by linarith) (X i))) hε

#print axioms ScaleTight
#print axioms Subcritical
#print axioms Grows
#print axioms LowerTight
#print axioms UpperTight
#print axioms Localized
#print axioms ScaleTight.subcritical
#print axioms tail_forced
#print axioms negligible

end ADM.Gowdy.VolumeEscape

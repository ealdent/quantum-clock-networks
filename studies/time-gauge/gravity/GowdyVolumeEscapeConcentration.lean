import GowdyVolumeEscapeWindow

/-! # Uniform concentration of the crossing law at inverse energy scale -/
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

theorem Localized.bounds (hl : Localized u A X a)
    (p q : ℝ) (hε : 0 < ε) :
    ∃ l r : ℝ, l ≤ p ∧ q ≤ r ∧ ∀ᶠ i in u,
      below (A i) (X i) a l + ‖right r (slice (A i) a (X i))‖^2 < ε := by
  obtain ⟨l,h₁⟩ := hl.1 _ (half_pos hε)
  obtain ⟨r,h₂⟩ := hl.2 _ (half_pos hε)
  refine ⟨min l p,max r q,min_le_right _ _,le_max_right _ _,?_⟩
  filter_upwards [h₁,h₂] with i hi hj
  have he := add_lt_add (lt_of_le_of_lt (monotone_volume (A i) (X i) a (min_le_left l p)) hi)
    (lt_of_le_of_lt (monotone_right (A i) (X i) a (le_max_left r q)) hj)
  rwa [add_halves] at he

/-- A fixed multiple of 1/s² captures arbitrarily high crossing probability,
uniformly over a bounded set of volume thresholds. -/
theorem window (hg : Grows u s A) (hs : Tendsto s u atTop)
    (hk : ScaleTight u X) (hx : ∀ᶠ i in u, ‖X i‖ = 1) (hl : Localized u A X a)
    (p q : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ i in u, ∀ c ∈ Icc p q,
      1 - ε < ((crossing (A i) c).μ (X i)).real (Ioc (a-M/(s i)^2) (a+M/(s i)^2)) := by
  obtain ⟨D,hD,hc⟩ := hg (a-1) (a+1) (by linarith)
  obtain ⟨l,r,h₁,h₂,h₃⟩ := Localized.bounds hl p q (show 0 < ε/4 by positivity)
  obtain ⟨R,hR,ht⟩ := hk _ (show 0 < ε/32 by positivity)
  have hsmall : Tendsto (fun M : ℝ => (r-l)*R^2 / (M*D)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const hD)
  obtain ⟨M,hM,hM'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hsmall.eventually_lt_const (half_pos hε))).exists
  have hm : Tendsto (fun i => M / (s i)^2) u (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hs)
  refine ⟨M,hM,?_⟩
  filter_upwards [hc,h₃,ht,hx,hm.eventually_lt_const one_pos,
    hs.eventually (eventually_gt_atTop 0)] with i hi hj hp hu hv hs' c hc'
  have he := scaled_error (A i) hs' hM hv.le (h₁.trans hc'.1) (hc'.2.trans h₂)
    hD hi hR.le hu
  linarith only [he,hj,hp,hM']

#print axioms Localized.bounds
#print axioms window

end ADM.Gowdy.VolumeEscape

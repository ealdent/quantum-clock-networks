import GowdyVolumeEscapeFamily

/-! # Escape in both directions and the necessary linear scale of momenta -/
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

theorem future (hg : Grows u s A) (hs : Tendsto s u atTop) (hab : a < b)
    (hk : Subcritical u s X) (hx : ∀ᶠ i in u, ‖X i‖ ≤ 1) (hl : LowerTight u A X a) (r : ℝ) :
    Tendsto (fun i => below (A i) (X i) b r) u (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨l, hv⟩ := hl _ (half_pos hε)
  filter_upwards [hv,negligible hg hs hab hk hx l r (half_pos hε)] with i hi ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (below_nonneg _ _ _ _)]
  linarith only [hi,ht]

theorem past (hg : Grows u s A) (hs : Tendsto s u atTop) (hab : a < b)
    (hk : Subcritical u s X) (hx : ∀ᶠ i in u, ‖X i‖ ≤ 1) (hr : UpperTight u A X b) (l : ℝ) :
    Tendsto (fun i => ‖right l (slice (A i) a (X i))‖^2) u (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r, hv⟩ := hr _ (half_pos hε)
  filter_upwards [hv,negligible hg hs hab hk hx l r (half_pos hε)] with i hi ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (sq_nonneg _)]
  linarith only [hi,ht,below_add (A i) (X i) b r,below_add (A i) (X i) a l]

theorem two_slices (hg : Grows u s A) (hs : Tendsto s u atTop) (hab : a < b)
    (hx : ∀ᶠ i in u, ‖X i‖ = 1) (hl : LowerTight u A X a) (hr : UpperTight u A X b) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ i in u, 1/16 ≤ ‖X i - cut (d*s i) (X i)‖ := by
  obtain ⟨l, hp⟩ := hl (1/4) (by norm_num)
  obtain ⟨r, hq⟩ := hr (1/4) (by norm_num)
  have hu := hx.mono (fun _ h => h.le)
  have hh : ∀ᶠ i in u, 1/2 ≤ below (A i) (X i) b (max l r) - below (A i) (X i) a l := by
    filter_upwards [hx,hp,hq] with i hi ht hq'
    have ha := below_add (A i) (X i) b r
    rw [hi,one_pow] at ha
    have hm := slice_cone (A i) (le_refl b) (show r ≤ max l r + 3/4*(b-b) by
      simp) (X i)
    change below (A i) (X i) b r ≤ below (A i) (X i) b (max l r) at hm
    linarith only [ha,ht,hq',hm]
  simpa only [show (1/2:ℝ)/8 = 1/16 by norm_num] using
    tail_forced hg hs hab (le_max_left _ _) (by norm_num) hu hh

theorem incompatible [u.NeBot] (hg : Grows u s A) (hs : Tendsto s u atTop) (hab : a < b)
    (hk : Subcritical u s X) (hx : ∀ᶠ i in u, ‖X i‖ = 1) (hl : LowerTight u A X a) :
    ¬ UpperTight u A X b := by
  intro hr
  obtain ⟨d, hd, h⟩ := two_slices hg hs hab hx hl hr
  obtain ⟨i,hi,ht⟩ := (h.and ((hk d hd).eventually_lt_const (show (0:ℝ) < 1/16 by norm_num))).exists
  exact ht.not_ge hi

#print axioms future
#print axioms past
#print axioms two_slices
#print axioms incompatible

end ADM.Gowdy.VolumeEscape

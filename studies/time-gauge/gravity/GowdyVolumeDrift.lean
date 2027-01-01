import GowdyVolumeDriftRecover

/-! # Escape at both ends of the drift scale

For a normalized tight input, the two divergent drift regimes are exactly
escape to the right and left. These equivalences, like the finite-drift
criterion, permit changing radiation spaces and changing input laws.
-/
noncomputable section
namespace ADM.Gowdy.VolumeDrift
open History Filter MeasureTheory Set VolumeFlow VolumePack VolumeTight
open ArealFourier (fourier)
open ArealFree (W)
open Weyl (phase)
open VolumeSubtract (mass run)
open scoped Topology InnerProductSpace
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3200

variable {ι : Type*} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  {u : Filter ι} {X : ∀ i, Kin (E i)} {s t : ι → ℝ} {d ε : ℝ}

private theorem small (hs : Tendsto s u atTop) (d : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in u, 2*|d| / s i < ε :=
  ((tendsto_const_nhds (x := 2*|d|)).div_atTop hs).eventually_lt_const hε

theorem escape_right (hs : Tendsto s u atTop) (hx : ∀ᶠ i in u, OnInterval (s i) (X i))
    (hn : ∀ᶠ i in u, ‖X i‖ ≤ 1) (ht : LowerPosition u X)
    (hd : Tendsto (fun i => t i / s i ^ 2) u atTop) (c : ℝ) :
    Tendsto (fun i => mass c (run (t i) (X i))) u (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨l,hl⟩ := ht (ε/2) (half_pos hε)
  filter_upwards [hs.eventually (eventually_gt_atTop 0),hx,hn,hl,
    hd.eventually (eventually_ge_atTop (c-l)),small hs (c-l) (half_pos hε)]
    with i hi hiX hin hil hid hie
  have he := test_upper hi hiX hin hid c
  rw [sub_sub_cancel] at he
  change mass l (X i) < ε/2 at hil
  have hm : 0 ≤ mass c (run (t i) (X i)) := sq_nonneg _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hm]
  linarith only [he,hil,hie]

theorem escape_left (hs : Tendsto s u atTop) (hx : ∀ᶠ i in u, OnInterval (s i) (X i))
    (hn : ∀ᶠ i in u, ‖X i‖ = 1) (ht : UpperPosition u X)
    (hd : Tendsto (fun i => t i / s i ^ 2) u atBot) (c : ℝ) :
    Tendsto (fun i => mass c (run (t i) (X i))) u (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r,hr⟩ := ht (ε/2) (half_pos hε)
  filter_upwards [hs.eventually (eventually_gt_atTop 0),hx,hn,hr,
    hd.eventually (eventually_le_atBot (c-r)),small hs (c-r) (half_pos hε)]
    with i hi hiX hin hir hid hie
  have he := test_lower hi hiX hin.le hid c
  rw [sub_sub_cancel] at he
  have hpart := VolumeTight.partition (X i) r
  have hrun := VolumeTight.partition (run (t i) (X i)) c
  rw [hin,one_pow] at hpart
  rw [LinearIsometryEquiv.norm_map,hin,one_pow] at hrun
  have hm : mass c (run (t i) (X i)) ≤ 1 :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans hrun.le
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hm)]
  linarith only [he,hir,hie,hpart]

theorem right_iff (hs : Tendsto s u atTop) (hx : ∀ᶠ i in u, OnInterval (s i) (X i))
    (hn : ∀ᶠ i in u, ‖X i‖ = 1) (ht : TightPosition u X) :
    (∀ c : ℝ, Tendsto (fun i => mass c (run (t i) (X i))) u (𝓝 0)) ↔
      Tendsto (fun i => t i / s i ^ 2) u atTop := by
  refine ⟨?_,escape_right hs hx (hn.mono fun _ h => h.le) ht.1⟩
  intro hp
  obtain ⟨r,hr⟩ := ht.2 (1/4) (by norm_num)
  refine tendsto_atTop.mpr ?_
  intro d
  filter_upwards [hs.eventually (eventually_gt_atTop 0),hx,hn,hr,
    (hp (r+d)).eventually_lt_const (by norm_num : (0:ℝ) < 1/4),
    small hs d (by norm_num : (0:ℝ) < 1/4)] with i hi hiX hin hir him hie
  by_contra! hbad
  have he := test_lower hi hiX hin.le hbad.le (r+d)
  rw [add_sub_cancel_right] at he
  have hpart := VolumeTight.partition (X i) r
  rw [hin,one_pow] at hpart
  linarith only [he,hpart,hir,him,hie]

theorem left_iff (hs : Tendsto s u atTop) (hx : ∀ᶠ i in u, OnInterval (s i) (X i))
    (hn : ∀ᶠ i in u, ‖X i‖ = 1) (ht : TightPosition u X) :
    (∀ c : ℝ, Tendsto (fun i => mass c (run (t i) (X i))) u (𝓝 1)) ↔
      Tendsto (fun i => t i / s i ^ 2) u atBot := by
  refine ⟨?_,escape_left hs hx hn ht.2⟩
  intro hp
  obtain ⟨l,hl⟩ := ht.1 (1/4) (by norm_num)
  refine tendsto_atBot.mpr ?_
  intro d
  filter_upwards [hs.eventually (eventually_gt_atTop 0),hx,hn,hl,
    (hp (l+d)).eventually_const_lt (by norm_num : (3:ℝ)/4 < 1),
    small hs d (by norm_num : (0:ℝ) < 1/4)] with i hi hiX hin hil him hie
  by_contra! hbad
  have he := test_upper hi hiX hin.le hbad.le (l+d)
  rw [add_sub_cancel_right] at he
  change mass l (X i) < 1/4 at hil
  linarith only [he,hil,him,hie]


#print axioms escape_right
#print axioms escape_left
#print axioms right_iff
#print axioms left_iff
end ADM.Gowdy.VolumeDrift
